-- Prove2me | solution 1 for XYSort.finite_tape_fallback
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:02:42.562864+00:00
-- url     : https://prove2.me/submissions/0d4e82b9-8172-400f-8eb3-014dcd71f53b

import Definitions.hex_97.hex_87.Def_XYRuntime
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

open XYSort


namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

theorem radix_pos (m : ℕ) : 0 < radix P m := by
  unfold radix
  positivity

theorem survival_unit (t : ℕ) (s : State) :
    0 ≤ survival P X Y t s ∧ survival P X Y t s ≤ 1 := by
  induction t generalizing s with
  | zero => simp only [survival]; split <;> simp
  | succ t ih =>
    rw [survival]
    have hb : 0 < (radix P n : ℝ) := Nat.cast_pos.mpr (radix_pos P n)
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (ih _).1) hb.le, ?_⟩
    apply (div_le_iff₀ hb).mpr
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun (w : Fin (radix P n)) _ => (ih (step P X Y s w)).2))

theorem survival_mono (s : State) : Antitone (fun t => survival P X Y t s) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing s with
  | zero =>
    by_cases h : halted P s = true
    · have he : instruction P s = .halt := by
        unfold halted at h
        cases hx : instruction P s <;> simp [hx] at h ⊢
      have st : ∀ w, step P X Y s w = s := by intro w; simp [step, he]
      simp [survival, st, h]
    · simpa [survival, h] using (survival_unit P X Y 1 s).2
  | succ t ih =>
    conv_lhs => rw [survival]
    conv_rhs => rw [survival]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ih _)
      (Nat.cast_nonneg _)

theorem truncated_bound (a b t : ℕ) (stop : tailProb P X Y b = 0) :
    ∑ i ∈ Finset.range t, tailProb P X Y i ≤
      a + (b : ℝ) * tailProb P X Y a := by
  let f := tailProb P X Y
  have hm : Antitone f := survival_mono P X Y (start n)
  have hp : ∀ i, 0 ≤ f i := fun i => (survival_unit P X Y i _).1
  have ht : ∑ i ∈ Finset.range t, f i ≤ ∑ i ∈ Finset.range (a+b), f i := by
    rcases le_total t (a+b) with h|h
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hp i)
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      have hbi : b ≤ i := by simp at hi; omega
      exact le_antisymm ((hm hbi).trans_eq stop) (hp i)
  apply ht.trans
  rw [Finset.sum_range_add]
  apply add_le_add
  · simpa [f, tailProb] using Finset.sum_le_sum (s := Finset.range a)
      (fun i _ => (survival_unit P X Y i (start n)).2)
  · simpa [f] using Finset.sum_le_sum (s := Finset.range b)
      (fun i _ => hm (Nat.le_add_right a i))

theorem fallback (hn : 2 ≤ n) (c d e : ℕ)
    (fast : tailProb P X Y (c * budget n) * (n : ℝ)^5 ≤ (e : ℝ))
    (stop : tailProb P X Y (d * (n^2 * (Nat.log 2 n + 1))) = 0) :
    meanAtMost P X Y ((c + d*e) * budget n) := by
  have hlog : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self 2 (by omega)
  have h2 : n^2 * (Nat.log 2 n + 1) ≤ n^5 := by
    calc
      _ ≤ n^2 * n := Nat.mul_le_mul_left _ hlog
      _ = n^3 := by ring
      _ ≤ n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : 1 ≤ budget n := by
    change 0 < budget n
    unfold budget
    have : 0 < n := by omega
    positivity
  intro t
  apply (truncated_bound P X Y (c * budget n) _ t stop).trans
  rw [Nat.add_mul, Nat.cast_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ((d * n^5 : ℕ) : ℝ) * tailProb P X Y (c * budget n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h2))
        (survival_unit P X Y _ _).1
    _ = (d : ℝ) * (tailProb P X Y (c * budget n) * (n : ℝ)^5) := by push_cast; ring
    _ ≤ ((d * e : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left fast (Nat.cast_nonneg _)
    _ ≤ _ := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ h3)

def width : Instr → ℕ
  | .query _ l r => max l.length r.length
  | _ => 0

theorem arity_bound : ∃ C : ℕ, ∀ (s : State) d l r,
    instruction P s = .query d l r → l.length ≤ C ∧ r.length ≤ C := by
  refine ⟨(P.code.map width).sum, ?_⟩
  have h : ∀ (L : List Instr) (i : ℕ), width (L[i]?.getD .halt) ≤ (L.map width).sum := by
    intro L
    induction L with
    | nil => simp [width]
    | cons a L ih =>
      intro i
      cases i with
      | zero => simp
      | succ i => simpa using (ih i).trans (Nat.le_add_left _ (width a))
  intro s d l r he
  have hu : width (instruction P s) ≤ _ := h P.code s.pc
  rw [he] at hu
  exact max_le_iff.mp hu

end XYSort

namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def fits (B : ℕ) (s : State) : Prop :=
  (∀ i, s.reg i < B) ∧ (∀ i, s.mem i < B) ∧ (∀ i ≥ B, s.mem i = 0)

theorem input_fits : n < radix P n := by
  apply Nat.lt_pow_of_log_lt (by decide : 1 < 2)
  have h : Nat.log 2 n ≤ Nat.log 2 (n+1) := Nat.log_mono_right (b := 2) (Nat.le_succ n)
  rw [Nat.succ_mul]
  omega

theorem step_fits (s : State) (h : fits (radix P n) s) (w : Fin (radix P n)) :
    fits (radix P n) (step P X Y s w) := by
  have hw : ∀ d v : ℕ, fits (radix P n)
      ⟨s.pc+1, fun i => if i = d then v % radix P n else s.reg i, s.mem⟩ := by
    intro d v
    refine ⟨fun i => ?_, h.2⟩
    dsimp
    split
    · exact Nat.mod_lt _ (radix_pos P n)
    · exact h.1 i
  unfold step
  dsimp only
  cases instruction P s with
  | store a x =>
    refine ⟨h.1, fun i => ?_, fun i hi => ?_⟩
    · dsimp; split
      · exact h.1 x
      · exact h.2.1 i
    · simp [ne_of_gt (lt_of_lt_of_le (h.1 a) hi), h.2.2 i hi]
  | halt => exact h
  | branchLE x y l => exact h
  | _ => exact hw _ _

theorem run_fits (tape : ℕ → Fin (radix P n)) (t : ℕ) :
    fits (radix P n) (run P X Y tape t) := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun _ => radix_pos P n, fun _ _ => rfl⟩
    simp only [run, start]; split
    · exact input_fits P
    · exact radix_pos P n
  | succ t ih => exact step_fits P X Y _ ih _

end XYSort


namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

noncomputable def runFrom (s : State) (tape : ℕ → Fin (radix P n)) : ℕ → State
  | 0 => s
  | t+1 => step P X Y (runFrom s tape t) (tape t)

theorem runFrom_add (s : State) (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y s tape (a+b) =
    runFrom P X Y (runFrom P X Y s tape a) (fun i => tape (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,runFrom,ih,runFrom]

theorem runFrom_one (s : State) (tape : ℕ → Fin (radix P n)) :
    runFrom P X Y s tape 1 = step P X Y s (tape 0) := rfl

theorem runFrom_start (tape : ℕ → Fin (radix P n)) (t : ℕ) :
    runFrom P X Y (start n) tape t = run P X Y tape t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih,run]

theorem runFrom_congr (s : State) (u v : ℕ → Fin (radix P n)) {t : ℕ}
    (h : ∀ k < t, u k = v k) :
    runFrom P X Y s u t = runFrom P X Y s v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom,runFrom,ih (fun k hk => h k (by omega)),h t (by omega)]

theorem runFrom_halted {s : State} (h : halted P s = true)
    (tape : ℕ → Fin (radix P n)) (t : ℕ) : runFrom P X Y s tape t = s := by
  have stop : instruction P s = .halt := by
    unfold halted at h
    cases hx : instruction P s <;> simp [hx] at h ⊢
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih]; simp [step,stop]

theorem run_halted (tape : ℕ → Fin (radix P n)) {t u : ℕ} (h : halted P (run P X Y tape t) = true)
    (le : t ≤ u) : run P X Y tape u = run P X Y tape t := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← runFrom_start,runFrom_add,runFrom_start]
  exact runFrom_halted P X Y h _ _

end XYSort


namespace XYSort
open Finset

abbrev Words (P : Program) (n t : ℕ) := Fin t → Fin (radix P n)
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def padWords {t : ℕ} (w : Words P n t) (i : ℕ) : Fin (radix P n) :=
  if h : i < t then w ⟨i,h⟩ else ⟨0,radix_pos P n⟩

noncomputable def terminal (s : State) {t : ℕ} (w : Words P n t) :=
  runFrom P X Y s (padWords P w) t

theorem terminal_cons (s : State) {t : ℕ} (a : Fin (radix P n)) (w : Words P n t) :
    terminal P X Y s ((Fin.consEquiv (fun _ : Fin (t+1) => Fin (radix P n))) (a,w)) =
      terminal P X Y (step P X Y s a) w := by
  let u : Words P n (t+1) := Fin.cons a w
  have ha : padWords P u 0 = a := by
    rw [padWords,dif_pos (by omega)]
    exact Fin.cons_zero _ _
  change runFrom P X Y s (padWords P u) (t+1) = _
  conv_lhs => arg 6; rw [Nat.add_comm]
  rw [runFrom_add,runFrom_one,ha]
  apply runFrom_congr
  intro i hi
  rw [Nat.add_comm 1 i,padWords,padWords,dif_pos (by omega),dif_pos hi]
  exact Fin.cons_succ _ _ ⟨i,hi⟩

noncomputable def unhalted (s : State) (t : ℕ) : Finset (Words P n t) :=
  univ.filter fun w => halted P (terminal P X Y s w) = false

private theorem count_unhalted (s : State) (t : ℕ) :
    ((unhalted P X Y s (t+1)).card : ℝ) =
      ∑ a, ((unhalted P X Y (step P X Y s a) t).card : ℝ) := by
  unfold unhalted
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin (radix P n))),
    Fintype.sum_prod_type]
  simp only [terminal_cons]

theorem survival_count (s : State) (t : ℕ) :
    survival P X Y t s * (radix P n:ℝ)^t = (unhalted P X Y s t).card := by
  induction t generalizing s with
  | zero =>
    cases h : halted P s <;> simp [survival,h,unhalted,terminal,runFrom]
  | succ t ih =>
    have pos : (0:ℝ) < radix P n := Nat.cast_pos.mpr (radix_pos P n)
    rw [survival,count_unhalted,pow_succ,← mul_assoc,mul_right_comm,
      div_mul_cancel₀ _ pos.ne',sum_mul]
    exact sum_congr rfl fun _ _ => ih _

/-- The recursive survival function of the submitted definition coincides
with uniform counting of all word strings, including words at unused steps. -/
theorem tail_fraction (t : ℕ) : tailProb P X Y t =
    ((unhalted P X Y (start n) t).card:ℝ) / Fintype.card (Words P n t) := by
  have pos : (0:ℝ) < radix P n := Nat.cast_pos.mpr (radix_pos P n)
  rw [tailProb,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  exact (eq_div_iff (pow_pos pos _).ne').mpr (survival_count P X Y _ _)

theorem tail_bad {t : ℕ} (B : Finset (Words P n t))
    (fast : ∀ w ∉ B, ∃ i ≤ t, halted P (run P X Y (padWords P w) i) = true) :
    tailProb P X Y t ≤ (B.card:ℝ)/Fintype.card (Words P n t) := by
  rw [tail_fraction]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  by_contra hn
  obtain ⟨i,le,ok⟩ := fast w hn
  have bad := (mem_filter.mp hw).2
  rw [terminal,runFrom_start,run_halted P X Y _ ok le,ok] at bad
  contradiction

theorem tail_zero {t : ℕ} (stop : ∀ tape, ∃ i ≤ t, halted P (run P X Y tape i) = true) :
    tailProb P X Y t = 0 := by
  have h := tail_bad P X Y (t := t) ∅ (fun w _ => stop (padWords P w))
  simp only [card_empty,Nat.cast_zero,zero_div] at h
  exact le_antisymm h (survival_unit P X Y _ _).1

end XYSort


namespace XYSort

/-- Section 6.5, with finite word counts for the fast event. Correctness is
required only at the cap since the machine freezes when it halts. -/
theorem tape_reduction (P : Program) (c d e N : ℕ) (hN : 2 ≤ N)
    (impl : ∀ (n : ℕ) (X Y : Fin n → ℝ),
      let a := c * budget n
      let b := d * (n^2 * (Nat.log 2 n + 1)) + 1
      2*n^2 ≤ radix P n ∧
      (∀ tape, halted P (run P X Y tape b) = true ∧ sortedOutput X Y (run P X Y tape b)) ∧
      (N ≤ n → ∃ B : Finset (Fin a → Fin (radix P n)),
        (B.card:ℝ) / (radix P n:ℝ)^a * (n:ℝ)^5 ≤ (e:ℝ) ∧
        ∀ tape : ℕ → Fin (radix P n), (fun i : Fin a => tape i.val) ∉ B →
          halted P (run P X Y tape a) = true)) :
    lasVegas P ∧ ∃ C : ℕ, 0 < C ∧ ∀ n ≥ N, ∀ X Y : Fin n → ℝ,
      meanAtMost P X Y (C * budget n) ∧
      tailProb P X Y (C * budget n) * (n:ℝ)^5 ≤ (C:ℝ) := by
  constructor
  · intro n X Y
    obtain ⟨fit,slow,_⟩ := impl n X Y
    let b := d * (n^2 * (Nat.log 2 n + 1)) + 1
    refine ⟨fit,?_,b,?_⟩
    · intro w t ht
      rcases le_total t b with le|le
      · rw [← run_halted P X Y w ht le]
        exact (slow w).2
      · rw [run_halted P X Y w (slow w).1 le]
        exact (slow w).2
    · intro t
      have stop : tailProb P X Y b = 0 :=
        tail_zero P X Y (fun w => ⟨b,le_rfl,(slow w).1⟩)
      simpa only [stop,mul_zero,add_zero] using truncated_bound P X Y b b t stop
  · refine ⟨c + (d+1)*e + e + 1,by omega,?_⟩
    intro n hn X Y
    obtain ⟨_,slow,f⟩ := impl n X Y
    obtain ⟨B,prob,ok⟩ := f hn
    have fast : tailProb P X Y (c * budget n) * (n:ℝ)^5 ≤ (e:ℝ) := by
      have h := tail_bad P X Y B (by
        intro w hw
        refine ⟨_,le_rfl,ok (padWords P w) ?_⟩
        simpa only [padWords, Fin.isLt, dif_pos, Fin.eta] using hw)
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow] at h
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^5)).trans prob
    have hpos : 0 < n := by omega
    have stop : tailProb P X Y ((d+1)*(n^2*(Nat.log 2 n+1))) = 0 := by
      apply tail_zero
      intro w
      refine ⟨_,?_,(slow w).1⟩
      have : 0 < n^2*(Nat.log 2 n+1) := by positivity
      rw [Nat.succ_mul]
      omega
    constructor
    · intro t
      exact (fallback P X Y (by omega) c (d+1) e fast stop t).trans
        (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
    · have hm : Antitone (tailProb P X Y) := survival_mono P X Y _
      have le : c ≤ c + (d+1)*e + e + 1 := by omega
      exact (mul_le_mul_of_nonneg_right (hm (Nat.mul_le_mul_right _ le)) (by positivity)).trans
        (fast.trans (Nat.cast_le.mpr (by omega)))
end XYSort

theorem solution (P : Program) (c d e N : ℕ) (hN : 2 ≤ N)
    (impl : ∀ (n : ℕ) (X Y : Fin n → ℝ),
      let a := c * budget n
      let b := d * (n^2 * (Nat.log 2 n + 1)) + 1
      2*n^2 ≤ radix P n ∧
      (∀ tape, halted P (run P X Y tape b) = true ∧ sortedOutput X Y (run P X Y tape b)) ∧
      (N ≤ n → ∃ B : Finset (Fin a → Fin (radix P n)),
        (B.card:ℝ) / (radix P n:ℝ)^a * (n:ℝ)^5 ≤ (e:ℝ) ∧
        ∀ tape : ℕ → Fin (radix P n), (fun i : Fin a => tape i.val) ∉ B →
          halted P (run P X Y tape a) = true)) :
    lasVegas P ∧ ∃ C : ℕ, 0 < C ∧ ∀ n ≥ N, ∀ X Y : Fin n → ℝ,
      meanAtMost P X Y (C * budget n) ∧
      tailProb P X Y (C * budget n) * (n:ℝ)^5 ≤ (C:ℝ) := by
  exact XYSort.tape_reduction P c d e N hN impl
