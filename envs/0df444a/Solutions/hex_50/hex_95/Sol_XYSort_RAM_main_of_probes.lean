-- Prove2me | solution 1 for XYSort.RAM.main_of_probes
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:48.163682+00:00
-- url     : https://prove2.me/submissions/bc5f0591-9de4-48fb-b253-c36594e38202

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_c8.hex_6e.Thm_XYSort_RAM_tape_to_solver

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.RealOrder
section
namespace XYSort
open Finset Filter
variable {n : ℕ}
theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.Runtime
section
namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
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

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

/-- The two output words per cell fit even when the input is empty. -/
theorem radix_output_space (n : ℕ) (hP : 15 ≤ P.factor) :
    2*n^2 ≤ radix P n := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ ≤ (n+1+1) * (n+1+1)^2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (n+1+1)^3 := Nat.pow_succ'.symm
      _ ≤ (n+1+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := (radix_lower P _).le

end XYSort
end

-- Solutions.RunFrom
section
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
end

-- Solutions.FiniteTape
section
namespace XYSort
open Finset
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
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
end

-- Solutions.Reduction
section
namespace XYSort
/-- The capped implementation obligations of Section 6.5. -/
def CappedSort (P : Program) (c d e N : ℕ) : Prop :=
  2 ≤ N ∧ ∀ (n : ℕ) (X Y : Fin n → ℝ),
    2*n^2 ≤ radix P n ∧
    (∀ (tape : ℕ → Fin (radix P n)) (t : ℕ),
      halted P (run P X Y tape t) = true → sortedOutput X Y (run P X Y tape t)) ∧
    tailProb P X Y (d * (n^2 * (Nat.log 2 n + 1)) + 1) = 0 ∧
    (N ≤ n → tailProb P X Y (c * budget n) * (n : ℝ)^5 ≤ (e : ℝ))

theorem capped_reduction (impl : ∃ P c d e N, CappedSort P c d e N) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨P,c,d,e,N,hN,h⟩ := impl
  refine ⟨P, ?_, c + (d+1)*e + e + 1, N, by omega, hN, ?_⟩
  · intro n X Y
    obtain ⟨fit,correct,stop,_⟩ := h n X Y
    refine ⟨fit,correct,d * (n^2 * (Nat.log 2 n + 1)) + 1, fun t => ?_⟩
    -- Use the cap for both cutoffs.
    have hb := truncated_bound P X Y (d * (n^2 * (Nat.log 2 n + 1)) + 1) _ t stop
    rw [stop, mul_zero, add_zero] at hb
    exact hb
  · intro n hn X Y
    obtain ⟨_,_,stop,fast⟩ := h n X Y
    have hm : Antitone (tailProb P X Y) := survival_mono P X Y (start n)
    have hp : 0 < n := by omega
    have ht : 1 ≤ n^2 * (Nat.log 2 n + 1) := by
      change 0 < _
      positivity
    have hz : tailProb P X Y ((d+1) * (n^2 * (Nat.log 2 n + 1))) = 0 := by
      apply le_antisymm _ (survival_unit P X Y _ _).1
      apply LE.le.trans _ stop.le
      apply hm
      rw [Nat.succ_mul]
      omega
    constructor
    · intro t
      exact (fallback P X Y (by omega) c (d+1) e (fast hn) hz t).trans
        (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega)))
    · apply le_trans (mul_le_mul_of_nonneg_right (hm (Nat.mul_le_mul_right _ (by
        exact Nat.le_add_right c ((d+1)*e+e+1) |>.trans_eq (by ring)))) (by positivity))
      exact (fast hn).trans (Nat.cast_le.mpr (by omega))

end XYSort
end

-- Solutions.Structured
section
namespace XYSort.RAM
def initial (n : ℕ) : Data := ⟨(start n).reg,(start n).mem⟩

namespace Cmd
@[simp] theorem length_code (c : Cmd) (pc : ℕ) : (c.code pc).length = c.size := by
  induction c generalizing pc with
  | skip => rfl
  | prim => rfl
  | seq a b ih jh => simp [code,size,ih,jh]
  | ifLE x y yes no ih jh => simp [code,size,ih,jh]; omega
  | whileLE x y body ih => simp [code,size,ih]; omega

end Cmd
variable {P : Program} {pc n t u x y label : ℕ} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {s m z : Data} {c : Cmd}
namespace Segment
theorem whole (P : Program) : Segment P 0 P.code := by
  intro i op hi
  rwa [zero_add]

theorem cons {op : Instr} {L : List Instr} (h : Segment P pc (op :: L)) :
    P.code[pc]? = some op ∧ Segment P (pc+1) L := by
  refine ⟨h 0 op rfl,?_⟩
  intro i a hi
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) a hi

theorem append {A B : List Instr} (h : Segment P pc (A ++ B)) :
    Segment P pc A ∧ Segment P (pc+A.length) B := by
  constructor
  · intro i op hi
    have lt : i < A.length := by
      by_contra! he
      rw [List.getElem?_eq_none he] at hi
      contradiction
    exact h _ _ ((List.getElem?_append_left lt).trans hi)
  · intro i op hi
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hi]

theorem append_code {B : List Instr} (h : Segment P pc (c.code pc ++ B)) :
    Segment P pc (c.code pc) ∧ Segment P (pc+c.size) B := by
  simpa only [Cmd.length_code] using h.append

end Segment
theorem instruction_at {op : Instr} (h : P.code[pc]? = some op) (s : Data) :
    instruction P (s.atPC pc) = op := by
  simp [instruction, Data.atPC, h]

theorem step_prim {p : Prim} (h : P.code[pc]? = some p.instr)
    (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = (p.eval P X Y s coin).atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  cases p <;> rfl

theorem step_le (h : P.code[pc]? = some (.branchLE x y label))
    (hle : s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC label := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hle]

theorem step_gt (h : P.code[pc]? = some (.branchLE x y label))
    (hgt : ¬ s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hgt]

theorem step_jump (h : P.code[pc]? = some (.branchLE 0 0 label))
    (coin : Fin (radix P n)) : step P X Y (s.atPC pc) coin = s.atPC label :=
  step_le h le_rfl coin

theorem runFrom_split (P : Program) (X Y : Fin n → ℝ) (u : State)
    (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y u tape (a+b) =
      runFrom P X Y (runFrom P X Y u tape a) (dropTape tape a) b :=
  runFrom_add P X Y u tape a b

/-- Compiled commands work in any surrounding code, with exactly the
same state changes, tape positions and elapsed time as the derivation. -/
theorem Exec.runFrom_eq (h : Exec P X Y tape c s t z) (seg : Segment P pc (c.code pc)) :
    runFrom P X Y (s.atPC pc) tape t = z.atPC (pc+c.size) := by
  induction h generalizing pc with
  | skip => rfl
  | prim p =>
    rw [Cmd.code] at seg
    exact step_prim seg.cons.1 _
  | seq ha hb iha ihb =>
    rw [Cmd.code] at seg
    obtain ⟨sa,sb⟩ := seg.append_code
    rw [runFrom_split,iha sa,ihb sb,Cmd.size,Nat.add_assoc]
  | @ifTrue tape x y yes no s z t hle hyes ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    have syes := rest.append_code.2.cons.2
    rw [runFrom_split,runFrom_one,step_le test hle,ih syes,Cmd.size]
    simp only [Nat.add_assoc]
  | @ifFalse tape x y yes no s z t hgt hno ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨sno,tail⟩ := rest.append_code
    rw [runFrom,runFrom_split,runFrom_one,step_gt test hgt,ih sno,
      step_jump tail.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | whileFalse hgt =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    rw [show 2 = 1+1 by rfl,runFrom,runFrom_one,step_gt test hgt,
      step_jump rest.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | @whileTrue tape x y body s m z t u hle hbody hloop ihbody ihloop =>
    have full := seg
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨inside,tail⟩ := rest.cons.2.append_code
    rw [runFrom_split,runFrom,runFrom_split,runFrom_one,step_le test hle,ihbody inside,
      step_jump tail.cons.1,ihloop full]

theorem Cmd.halted_end (c : Cmd) (factor : ℕ) (s : Data) :
    halted (c.program factor) (s.atPC c.size) = true := by
  have h : (c.program factor).code.length ≤ c.size := by simp [program]
  simp [halted,instruction,Data.atPC,List.getElem?_eq_none h]

/-- Whole program execution, starting at the stipulated RAM input and
halting via the implicit halt at the end of the instruction list. -/
theorem Exec.run_eq {factor : ℕ} {tape : ℕ → Fin (radix (c.program factor) n)}
    (h : Exec (c.program factor) X Y tape c (initial n) t z) :
    run (c.program factor) X Y tape t = z.atPC c.size ∧
    halted (c.program factor) (run (c.program factor) X Y tape t) = true := by
  have hs : Segment (c.program factor) 0 (c.code 0) := Segment.whole _
  have he := h.runFrom_eq hs
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start,zero_add] at he
  exact ⟨he,by rw [he,c.halted_end]⟩

end XYSort.RAM
end

-- Solutions.CompiledReduction
section
namespace XYSort.RAM
open Finset
/-- The slow bound and output specification concern every tape. For the
fast bound only the fraction of bad *finite* word strings is needed. -/
def TimedSort (cmd : Cmd) (factor c d e N : ℕ) : Prop :=
  15 ≤ factor ∧ 2 ≤ N ∧
  let P := cmd.program factor
  ∀ (n : ℕ) (X Y : Fin n → ℝ),
    (∀ tape, ∃ t ≤ d * (n^2 * (Nat.log 2 n + 1)) + 1, ∃ z,
      Exec P X Y tape cmd (initial n) t z ∧ sortedOutput X Y (z.atPC cmd.size)) ∧
    (N ≤ n → ∃ B : Finset (Words P n (c*budget n)),
      (B.card:ℝ) / Fintype.card (Words P n (c*budget n)) * (n:ℝ)^5 ≤ (e:ℝ) ∧
      ∀ w ∉ B, ∃ t ≤ c*budget n, ∃ z, Exec P X Y (padWords P w) cmd (initial n) t z)

theorem timed_to_capped {cmd : Cmd} {factor c d e N : ℕ}
    (h : TimedSort cmd factor c d e N) : CappedSort (cmd.program factor) c d e N := by
  obtain ⟨hf,hn,all⟩ := h
  let P := cmd.program factor
  refine ⟨hn,?_⟩
  intro n X Y
  obtain ⟨slow,fast⟩ := all n X Y
  refine ⟨radix_output_space P n hf,?_,tail_zero P X Y ?_,?_⟩
  · intro tape t ht
    obtain ⟨u,_,z,exec,ok⟩ := slow tape
    obtain ⟨eq,stop⟩ := exec.run_eq
    have same : run P X Y tape t = run P X Y tape u := by
      rcases le_total t u with le|le
      · exact (run_halted P X Y tape ht le).symm
      · exact run_halted P X Y tape stop le
    exact (same.trans eq).symm ▸ ok
  · intro tape
    obtain ⟨t,le,z,exec,_⟩ := slow tape
    exact ⟨t,le,exec.run_eq.2⟩
  · intro hN
    obtain ⟨B,prob,ok⟩ := fast hN
    apply le_trans _ prob
    refine mul_le_mul_of_nonneg_right (tail_bad P X Y B ?_) (by positivity)
    intro w hw
    obtain ⟨t,le,z,exec⟩ := ok w hw
    exact ⟨t,le,exec.run_eq.2⟩

/-- A timed certificate for a single fixed structured command suffices
for the exact goal of the mission. -/
theorem compiled_reduction (impl : ∃ cmd factor c d e N, TimedSort cmd factor c d e N) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨cmd,factor,c,d,e,N,h⟩ := impl
  exact capped_reduction ⟨_,c,d,e,N,timed_to_capped h⟩

end XYSort.RAM
end

-- Solutions.FillWords
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) {a m : ℕ}
private def afterWord (s : Data) (B w : ℕ) : Data :=
  ((s.write B 4 w).store 1 4).write B 1 (s.reg 1 + s.reg 3)

private theorem exec_fillWord :
    Exec P X Y tape fillWord s 3 (afterWord s (radix P n) (tape 0).val) :=
  .seq (.prim (.random 4)) (.seq (.prim (.store 1 4)) (.prim (.bin 1 .add 1 3)))

/-- Each iteration takes a true guard, three instructions, and a back jump.
The false guard and exit jump cost the final two steps, including for m=0. -/
theorem exec_fillWords (ha : 0 < a) (h1 : s.reg 1 = a)
    (h2 : s.reg 2 = a+m-1) (h3 : s.reg 3 = 1) (hb : a+m < radix P n) :
    ∃ z, Exec P X Y tape fillWords s (5*m+2) z ∧ z.reg 1 = a+m ∧
      (∀ j, j ≠ 1 → j ≠ 4 → z.reg j = s.reg j) ∧
      (∀ i < m, z.mem (a+i) = (tape (5*i+1)).val) ∧
      (∀ i, i < a ∨ a+m ≤ i → z.mem i = s.mem i) := by
  induction m generalizing a s tape with
  | zero =>
    have hg : ¬ s.reg 1 ≤ s.reg 2 := by omega
    exact ⟨s,.whileFalse hg,h1,fun _ _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl⟩
  | succ m ih =>
    let w := tape 1
    let r := afterWord s (radix P n) w.val
    have reg (j : ℕ) (hj : j ≠ 1) (hk : j ≠ 4) : r.reg j = s.reg j := by
      simp [r,afterWord,Data.write,Data.store,hj,hk]
    have mem (i : ℕ) : r.mem i = if i = a then w.val else s.mem i := by
      simp [r,afterWord,Data.write,Data.store,h1,Nat.mod_eq_of_lt w.isLt]
    have r1 : r.reg 1 = a+1 := by
      have hi : a+1 < radix P n := by omega
      simp [r,afterWord,Data.write,h1,h3,Nat.mod_eq_of_lt hi]
    have r2 : r.reg 2 = a+1+m-1 := by
      rw [reg 2 (by decide) (by decide),h2]
      omega
    have r3 : r.reg 3 = 1 := (reg 3 (by decide) (by decide)).trans h3
    obtain ⟨z,loop,hz,rest,inside,outside⟩ :=
      ih (dropTape tape 5) r (Nat.succ_pos a) r1 r2 r3 (by omega)
    refine ⟨z,?_,by omega,fun j hj hk => (rest j hj hk).trans (reg j hj hk),?_,?_⟩
    · have hg : s.reg 1 ≤ s.reg 2 := by omega
      rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
      exact .whileTrue hg (exec_fillWord P X Y (dropTape tape 1) s) loop
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,outside a (Or.inl (Nat.lt_succ_self _)),mem,if_pos rfl]
      | succ i =>
        rw [show a+i.succ = a+1+i by omega,inside i (by omega),dropTape,
          show 5+(5*i+1) = 5*i.succ+1 by omega]
    · intro i hi
      rw [outside i (by omega),mem,if_neg (by omega)]

end XYSort.RAM
end

-- Solutions.RandomSubset
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] {B s : ℕ}
/-- When all words are distinct, their ranks are a permutation of the
integers from 0 through card V minus one. -/
theorem firstWords_card (w : V → Fin B) (hs : s ≤ Fintype.card V)
    (hw : Function.Injective w) : (firstWords s w).card = s := by
  let r := fun v => (univ.filter fun u => w u < w v).card
  have lt (u v) (h : w u < w v) : r u < r v := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans h⟩,?_⟩
    intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u,h⟩))).2
  have inj : Function.Injective r := by
    intro u v he
    rcases lt_trichotomy (w u) (w v) with h|h|h
    · exact ((lt u v h).ne he).elim
    · exact hw h
    · exact ((lt v u h).ne he.symm).elim
  have all : univ.image r = range (Fintype.card V) := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ inj,card_univ,card_range])
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (card_lt_univ_of_notMem (x := u) (by simp))
  have head : (firstWords s w).image r = range s := by
    change (univ.filter (fun v => r v < s)).image r = _
    rw [← filter_image (p := fun i => i < s),all]
    ext v
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le hs,h⟩⟩
  rw [← card_image_of_injective _ inj,head,card_range]

end XYSort
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.QuerySize
section
namespace XYSort
variable {n : ℕ}
theorem query_size (hn : 4 ≤ n) : Fintype.card (Query (scales n)) ≤ n^5 := by
  have hn' : 0 < n := by omega
  have h := sampleLength_le (show 2 ≤ n by omega)
  have hb : scales n ≤ n^2 :=
    Nat.clog_le_of_le_pow (h.trans Nat.lt_two_pow_self.le)
  have hu : 2^(scales n) ≤ 2*n^2 := by
    by_cases he : 1 < sampleLength n
    · have ht : 0 < scales n := Nat.clog_pos (by decide) he
      have e : (scales n).pred + 1 = scales n := Nat.succ_pred_eq_of_pos ht
      conv_lhs => arg 2; rw [← e]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 ((Nat.pow_pred_clog_lt_self (by decide) he).le.trans h)
    · have hz : scales n ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
      rw [Nat.eq_zero_of_le_zero hz,pow_zero]
      exact Nat.succ_le_of_lt (by positivity)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ 2*n^2*(2*n^2) := Nat.mul_le_mul (by have := Nat.pow_pos (n:=2) hn'; omega) hu
    _ = 4*n^4 := by ring
    _ ≤ n*n^4 := Nat.mul_le_mul_right _ hn
    _ = n^5 := by ring

end XYSort
end

-- Solutions.ConcreteQueries (evaluations)
namespace XYSort
private theorem decodeQueries_fst (b : ℕ) {B m : ℕ} (w : Fin m → Fin B) (i : Fin m) :
    (decodeQueries b w i).1.val = ((w i).val % ((b+1)*2^b)) / 2^b := rfl

private theorem decodeQueries_snd (b : ℕ) {B m : ℕ} (w : Fin m → Fin B) (i : Fin m) :
    (decodeQueries b w i).2.val = ((w i).val % ((b+1)*2^b)) % 2^b := rfl

end XYSort

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

set_option maxHeartbeats 700000 in
theorem destination_exec {b m : ℕ} (tape : ℕ → Fin (radix P n)) (s : Data)
    (w : Fin m → Fin (radix P n)) (i : Fin m) (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1)
    (h5 : s.reg 5 = b) (h6 : s.reg 6 = i.val)
    (mem : s.mem (1+n^2+i.val) = (w i).val)
    (space : 1+n^2+i.val < radix P n)
    (fit : (b+1)*2^b < radix P n)
    (large : 2^b+i.val+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight destinationCode) s 14 z ∧ z.mem = s.mem ∧
      (∀ j < 7, z.reg j = s.reg j) ∧ z.reg 8 = destination i (decodeQueries b w i) := by
  let B := radix P n
  let r := (w i).val % ((b+1)*2^b)
  let l := r / 2^b
  have pw : 0 < 2^b := Nat.two_pow_pos _
  have hb : b+1 < B := (Nat.le_mul_of_pos_right (b+1) pw).trans_lt fit
  have hp : 2^b < B := (Nat.le_mul_of_pos_left (2^b) (Nat.succ_pos b)).trans_lt fit
  have h₁ : n*n < B := by rw [← pow_two]; omega
  have h₂ : n*n+i.val < B := by rw [← pow_two]; omega
  have h₃ : n*n+i.val+1 < B := by rw [← pow_two]; omega
  have h₄ : s.mem (n*n+i.val+1) = (w i).val := by
    rw [show n*n+i.val+1 = 1+n^2+i.val by rw [pow_two]; omega,mem]
  have hr : r < B := (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos b) pw)).trans fit
  have hl : l ≤ b := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pw).mpr
    (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos b) pw)))
  have hu : 2^l ≤ 2^b := Nat.pow_le_pow_right (by decide) hl
  have hv : r % 2^b < B := (Nat.mod_lt _ pw).trans hp
  have hx : r % 2^b % 2^l < 2^b := (Nat.mod_lt _ (Nat.two_pow_pos l)).trans_le hu
  have hw : (w i).val < B := (w i).isLt
  have hq : 2^l < B := hu.trans_lt hp
  have hll : l < B := by omega
  have hy : r % 2^b % 2^l < B := hx.trans hp
  have hz : r % 2^b % 2^l + i.val < B := by omega
  have ha : r % 2^b % 2^l + i.val + 1 < B := by omega
  refine ⟨_,straight_exec P X Y destinationCode tape s,rfl,?_,?_⟩
  · intro j hj
    simp [destinationCode,calculate,Prim.eval,Data.write,show j ≠ 7 by omega,show j ≠ 8 by omega,
      show j ≠ 9 by omega,show j ≠ 10 by omega]
  · simp only [l,r,B] at hr hll hq hv hy hz ha
    unfold B at h₁ h₂ h₃ hw hp hb
    simp (config := {decide := true}) only [destinationCode,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h0,h3,h5,h6,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,
      Nat.mod_eq_of_lt h₃,h₄,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hll,Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt ha,
      destination,decodeQueries_fst,decodeQueries_snd]
    exact congrArg (· + 1) (Nat.add_comm _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

theorem indexCell_lt_iff (p q : Cell n) :
    (indexCell n p).val < (indexCell n q).val ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [indexCell_val,indexCell_val]
  have aux (x y : Cell n) (h : x.1 < y.1) :
      x.1.val*n + x.2.val < y.1.val*n + y.2.val := by
    have hm := Nat.mul_le_mul_right n (show x.1.val+1 ≤ y.1.val from h)
    rw [Nat.succ_mul] at hm
    omega
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · exact iff_of_true (aux p q h) (.inl h)
  · simp [h]
  · have := aux q p h
    omega

/-- The query instruction's three possible results. -/
noncomputable def sumCode (X Y : Fin n → ℝ) (p q : Cell n) : ℕ :=
  let a := X p.1 + Y p.2
  let b := X q.1 + Y q.2
  if a < b then 0 else if a = b then 1 else 2

theorem sumCode_le (X Y : Fin n → ℝ) (p q : Cell n) : sumCode X Y p q ≤ 2 := by
  unfold sumCode
  dsimp only
  split_ifs <;> decide

/-- Add one to the comparison code exactly when the first index is
not earlier. Division by two then resolves ties, including p=q. -/
theorem compare_formula (X Y : Fin n → ℝ) (p q : Cell n) :
    (sumCode X Y p q + (if (indexCell n q).val ≤ (indexCell n p).val then 1 else 0)) / 2 =
      if trueRank X Y p < trueRank X Y q then 0 else 1 := by
  simp only [trueRank_lt_iff,← indexCell_lt_iff]
  unfold sumCode
  dsimp only
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp only [h,if_true,true_or]
    split <;> decide
  · simp only [h,lt_self_iff_false,false_or,true_and,if_false,if_true]
    split_ifs <;> omega
  · simp only [h.not_gt, h.ne',if_false,false_and,or_self]
    split <;> decide

variable (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (p q : Cell n)
private theorem four_fits (p : Cell n) : 4 ≤ radix P n := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have h : 1 ≤ Nat.log 2 (n+1) :=
    Nat.le_log_of_pow_le (by decide) (show 2^1 ≤ n+1 by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ (P.factor+1) * (Nat.log 2 (n+1)+1) from
      (show 2 ≤ Nat.log 2 (n+1)+1 by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

set_option maxHeartbeats 500000 in
private theorem exec_compareSetup (h0 : s.reg 0 = n)
    (hp : s.reg 11 = (indexCell n p).val) (hq : s.reg 12 = (indexCell n q).val) :
    ∃ z, Exec P X Y tape (straight compareSetup) s 7 z ∧ z.mem = s.mem ∧
      (∀ j, j < 13 ∨ 17 < j → z.reg j = s.reg j) ∧ z.reg 13 = 2 ∧ z.reg 14 = 1 ∧
      z.reg 17 = sumCode X Y p q := by
  have h4 := four_fits P p
  have h2 : 2 < radix P n := by omega
  have h1 : 1 < radix P n := by omega
  have hi := input_fits (n := n) P
  have hc : sumCode X Y p q < radix P n := by have := sumCode_le X Y p q; omega
  obtain ⟨p1,p2⟩ := indexCell_decode p
  obtain ⟨q1,q2⟩ := indexCell_decode q
  refine ⟨_,straight_exec P X Y compareSetup tape s,rfl,?_,?_,?_,?_⟩
  · intro j hj
    simp only [compareSetup,calculate,Prim.eval,Data.write,show j ≠ 13 by omega,
      show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,show j ≠ 17 by omega,
      if_false]
  · exact Nat.mod_eq_of_lt h2
  · exact Nat.mod_eq_of_lt h1
  · simp (config := {decide := true}) only [compareSetup,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h0,hp,hq,p1,p2,q1,q2,
      Nat.mod_eq_of_lt (p.1.isLt.trans hi),Nat.mod_eq_of_lt (p.2.isLt.trans hi),
      Nat.mod_eq_of_lt (q.1.isLt.trans hi),Nat.mod_eq_of_lt (q.2.isLt.trans hi),
      readSum,Data.atPC,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      p.1.isLt,p.2.isLt,q.1.isLt,q.2.isLt,dif_pos,Fin.eta,add_zero]
    exact Nat.mod_eq_of_lt hc

/-- The no branch executes an unconditional jump, so the two outcomes cost
the same number of steps. -/
private theorem exec_adjust (h4 : 4 ≤ radix P n) (h14 : s.reg 14 = 1) (h17 : s.reg 17 ≤ 2) :
    ∃ z, Exec P X Y tape (.ifLE 12 11 (.bin 17 .add 17 14) .skip) s 2 z ∧
      z.mem = s.mem ∧ (∀ j, j ≠ 17 → z.reg j = s.reg j) ∧
      z.reg 17 = s.reg 17 + (if s.reg 12 ≤ s.reg 11 then 1 else 0) := by
  by_cases h : s.reg 12 ≤ s.reg 11
  · have fit : s.reg 17 + s.reg 14 < radix P n := by omega
    refine ⟨s.write (radix P n) 17 (s.reg 17 + s.reg 14),.ifTrue h (.prim _),
      rfl,fun j hj => if_neg hj,?_⟩
    rw [if_pos h]
    exact (Nat.mod_eq_of_lt fit).trans (congrArg (s.reg 17 + ·) h14)
  · exact ⟨s,.ifFalse h .skip,rfl,fun _ _ => rfl,by rw [if_neg h,Nat.add_zero]⟩

/-- Verified strict comparison, independent of the tape and with fixed cost.
The key order is exactly the tie-broken order of the real sums. -/
theorem exec_compareCells (h0 : s.reg 0 = n)
    (hp : s.reg 11 = (indexCell n p).val) (hq : s.reg 12 = (indexCell n q).val) :
    ∃ z, Exec P X Y tape compareCells s 10 z ∧ z.mem = s.mem ∧
      (∀ j, j < 13 ∨ 17 < j → z.reg j = s.reg j) ∧
      z.reg 17 = if trueRank X Y p < trueRank X Y q then 0 else 1 := by
  have h4 := four_fits P p
  obtain ⟨r,pre,rm,reg,h13,h14,h17⟩ := exec_compareSetup P X Y tape s p q h0 hp hq
  obtain ⟨u,adj,um,stable,hu⟩ := exec_adjust P X Y (dropTape tape 7) r h4 h14
    (h17.trans_le (sumCode_le X Y p q))
  let z := u.write (radix P n) 17 (u.reg 17 / u.reg 13)
  have last : Exec P X Y (dropTape (dropTape tape 7) 2) (.bin 17 .div 17 13) u 1 z :=
    .prim _
  refine ⟨z,.seq pre (.seq adj last),um.trans rm,?_,?_⟩
  · intro j hj
    have ne : j ≠ 17 := by omega
    exact (show z.reg j = u.reg j from if_neg ne).trans ((stable j ne).trans (reg j hj))
  · rw [reg 12 (by decide),reg 11 (by decide),hp,hq,h17] at hu
    have hz : z.reg 17 = (u.reg 17 / u.reg 13) % radix P n := rfl
    rw [hz,hu,stable 13 (by decide),h13,compare_formula]
    apply Nat.mod_eq_of_lt
    split <;> omega

theorem exec_compareAt (a b : ℕ) (hb : b ≠ 11) (space : n^2 ≤ radix P n)
    (h0 : s.reg 0 = n) (hp : s.mem (s.reg a) = (indexCell n p).val)
    (hq : s.mem (s.reg b) = (indexCell n q).val) :
    ∃ z, Exec P X Y tape (compareAt a b) s 12 z ∧ z.mem = s.mem ∧
      (∀ j, j < 11 ∨ 17 < j → z.reg j = s.reg j) ∧
      z.reg 11 = (indexCell n p).val ∧ z.reg 12 = (indexCell n q).val ∧ z.reg 17 ≤ 1 ∧
      (z.reg 17 = 0 ↔ trueRank X Y p < trueRank X Y q) := by
  let r := s.write (radix P n) 11 (s.mem (s.reg a))
  let u := r.write (radix P n) 12 (r.mem (r.reg b))
  have read₁ : Exec P X Y tape (.load 11 a) s 1 r := .prim _
  have read₂ : Exec P X Y (dropTape tape 1) (.load 12 b) r 1 u := .prim _
  have h11 : u.reg 11 = (indexCell n p).val := by
    simp [u,r,Data.write,hp,Nat.mod_eq_of_lt ((indexCell n p).isLt.trans_le space)]
  have h12 : u.reg 12 = (indexCell n q).val := by
    simp [u,r,Data.write,hb,hq,Nat.mod_eq_of_lt ((indexCell n q).isLt.trans_le space)]
  obtain ⟨z,exec,mem,reg,ord⟩ :=
    exec_compareCells P X Y (dropTape (dropTape tape 1) 1) u p q h0 h11 h12
  refine ⟨z,.seq read₁ (.seq read₂ exec),mem,?_,(reg 11 (by decide)).trans h11,
    (reg 12 (by decide)).trans h12,?_,?_⟩
  · intro j hj
    rw [reg j (by omega)]
    simp [u,r,Data.write,show j ≠ 11 by omega,show j ≠ 12 by omega]
  · rw [ord]; split <;> decide
  · simp [ord]

end XYSort.RAM
end

-- Solutions.Buckets
section
namespace XYSort
open Finset
variable {n d L k : ℕ} [NeZero d]
variable {a : Cell n → ℕ} {x : Cell n → Fin d} {p q : Cell n}
@[simp] theorem mem_bucket :
    p ∈ bucket x a k ↔ x p ≠ 0 ∧ sampleRank x a p = k := by
  simp [bucket]

theorem sampleRank_le_of_le (x : Cell n → Fin d) (h : a p ≤ a q) :
    sampleRank x a p ≤ sampleRank x a q := by
  apply card_le_card
  intro v hv
  obtain ⟨_,hx,hl⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_univ _,hx,hl.trans_le h⟩

theorem sampleRank_le_size (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :
    sampleRank x a p ≤ sampleSize x := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

/-- For a nonsampled entry, a sampled key precedes it exactly when the
sampled key's rank is strictly below the entry's insertion position. -/
theorem sample_before_iff {v : Cell n} (hv : x v = 0) :
    a v < a p ↔ sampleRank x a v < sampleRank x a p :=
  ⟨sampleRank_lt hv,fun h => lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)⟩

@[simp] theorem mem_rightBoundary :
    p ∈ rightBoundary x a k ↔ x p = 0 ∧ sampleRank x a p = k := by
  simp [rightBoundary]

theorem rightBoundary_card (ha : Function.Injective a) (x : Cell n → Fin d) (k : ℕ) :
    (rightBoundary x a k).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_rightBoundary.mp hp
  obtain ⟨hq,eq⟩ := mem_rightBoundary.mp hq
  exact sampleRank_inj ha hp hq (ep.trans eq.symm)

end XYSort
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
variable {P : ℕ → Bool} {s r lo hi : ℕ}
def windowCost (k : ℕ) := Nat.clog 2 (2*k+1)+2

def fullCost (s : ℕ) := Nat.clog 2 (s+1)+2

variable {n d : ℕ} [NeZero d]
theorem sampleEntry_spec (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) :
    x (sampleEntry x a ha i) = 0 ∧ sampleRank x a (sampleEntry x a ha i) = i.val :=
  Classical.choose_spec (sampleRank_existsUnique ha i.isLt).exists

end XYSort.Bucket
end

-- Solutions.ChargedFallback
section
namespace XYSort.Charged
variable {n : ℕ}
theorem sumCmp_eq (X Y : Fin n → ℝ) :
    sumCmp X Y = fun p q => decide (trueRank X Y p ≤ trueRank X Y q) := by
  funext p q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← not_lt,trueRank_lt_iff]
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']
  · simp [sumCmp,sumCode,h]
    omega
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']

end XYSort.Charged
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
def outputTime (n : ℕ) := 10*n^2+7

variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

variable (P : Program) (X Y : Fin n → ℝ)
private theorem setup_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (pos : 0 < base) (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base) :
    ∃ z, Exec P X Y tape (straight outputSetup) s 5 z ∧ z.mem = s.mem ∧
      z.reg 3 = 1 ∧ z.reg 20 = base ∧ z.reg 21 = base+n^2-1 ∧ z.reg 22 = 0 ∧
      ∀ j, j ≠ 3 → j ≠ 21 → j ≠ 22 → z.reg j = s.reg j := by
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hsum : base+n*n < radix P n := by rwa [← pow_two]
  have hsub : (base+n*n+radix P n - 1) % radix P n = base+n^2-1 := by
    rw [← pow_two, show base+n^2+radix P n-1 = radix P n + (base+n^2-1) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y outputSetup tape s,rfl,?_,?_,?_,?_,?_⟩
  · simp [outputSetup,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt hone]
  · simp [outputSetup,calculate,Prim.eval,Data.write,h20]
  · simp (config := {decide := true}) only [outputSetup,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h20,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hsum,hsub]
  · simp [outputSetup,calculate,Prim.eval,Data.write]
  · intro j h3 h21 h22
    simp [outputSetup,calculate,Prim.eval,Data.write,h3,h21,h22]

private theorem body_exec (w : ℕ → Fin (radix P n)) (s : Data) (x : Cell n)
    (space : 2*n^2 < radix P n) (hi : i < n^2)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h22 : s.reg 22 = 2*i)
    (hread : s.mem (s.reg 20) = (indexCell n x).val) :
    ∃ z, Exec P X Y w (straight outputBody) s 7 z ∧
      (∀ j, j ≠ 22 → j ≠ 23 → j ≠ 24 → z.reg j = s.reg j) ∧
      z.reg 22 = 2*(i+1) ∧
      ∀ j, z.mem j = if j = 2*i+1 then x.2.val else
        if j = 2*i then x.1.val else s.mem j := by
  have hm : (indexCell n x).val < radix P n := (indexCell n x).isLt.trans_le (by omega)
  have hf := x.1.isLt.trans (input_fits P)
  have hs := x.2.isLt.trans (input_fits P)
  have hj : 2*i+1 < radix P n := by omega
  have hj' : 2*i+1+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y outputBody w s,?_,?_,?_⟩
  · intro j h22' h23 h24
    simp [outputBody,calculate,Prim.eval,Data.write,Data.store,h22',h23,h24]
  · simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj']
    omega
  · intro j
    simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,h0,hread,Nat.mod_eq_of_lt hm,indexCell_div,indexCell_rem,
      Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hj]

def outsideOutput (j : ℕ) := j ≠ 3 ∧ (j < 20 ∨ 24 < j)

def pairWritten (z : Data) (i : ℕ) (x : Cell n) : Prop :=
  z.mem (2*i) = x.1.val ∧ z.mem (2*i+1) = x.2.val

/-- Formal postcondition for the emitting loop. The protected memory suffix
can include the next source address even when the arrays overlap. -/
theorem exec_outputLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (pos : 0 < base) (below : n^2 ≤ base)
    (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base)
    (ids : ∀ k, s.mem (base+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape outputLoop s (outputTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) ∧
      z.reg 20 = base+n^2 ∧ z.reg 22 = 2*n^2 := by
  obtain ⟨a,hinit,amem,a3,a20,a21,a22,arep⟩ := setup_exec P X Y tape s pos space h0 h20
  let I := fun (i : ℕ) (b : Data) =>
    b.reg 22 = 2*i ∧
    (∀ j, outsideOutput j → b.reg j = s.reg j) ∧
    (∀ k : Fin (n^2), k.val < i → pairWritten b k.val (order k)) ∧
    ∀ j, 2*i ≤ j → b.mem j = s.mem j
  have hI : I 0 a := by
    refine ⟨a22,?_,fun _ hk => (Nat.not_lt_zero _ hk).elim,fun j _ => congrFun amem j⟩
    intro j hj
    unfold outsideOutput at hj
    exact arep _ hj.1 (by omega) (by omega)
  have hstep (i : ℕ) (hi : i < n^2) (b : Data) (w : ℕ → Fin (radix P n))
      (b20 : b.reg 20 = base+i) (b21 : b.reg 21 = base+n^2-1) (b3 : b.reg 3 = 1)
      (inv : I i b) :
      ∃ d, Exec P X Y w (straight outputBody) b 7 d ∧
        d.reg 20 = base+i ∧ d.reg 21 = base+n^2-1 ∧ d.reg 3 = 1 ∧
        I (i+1) (d.write (radix P n) 20 (base+i+1)) := by
    obtain ⟨b22,breg,done,rest⟩ := inv
    have b0 := (breg 0 (by unfold outsideOutput; decide)).trans h0
    have hread : b.mem (b.reg 20) = (indexCell n (order ⟨i,hi⟩)).val := by
      rw [b20,rest _ (by omega)]
      exact ids ⟨i,hi⟩
    obtain ⟨d,hd,regs,next,mem⟩ :=
      body_exec P X Y w b _ (by omega) hi b0 b3 b22 hread
    refine ⟨d,hd,(regs 20 (by decide) (by decide) (by decide)).trans b20,
      (regs 21 (by decide) (by decide) (by decide)).trans b21,
      (regs 3 (by decide) (by decide) (by decide)).trans b3,?_,?_,?_,?_⟩
    · simpa [Data.write] using next
    · intro j hj
      have hkeep := breg j hj
      unfold outsideOutput at hj
      simp [Data.write, show j ≠ 20 by omega]
      exact (regs _ (by omega) (by omega) (by omega)).trans hkeep
    · intro k hk
      change pairWritten d k.val (order k)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he|hlt
      · have eq : k = ⟨i,hi⟩ := Fin.ext he
        subst k
        simp [pairWritten,mem]
      · obtain ⟨left,right⟩ := done k hlt
        unfold pairWritten
        rw [mem,mem,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        exact ⟨left,right⟩
    · intro j hj
      change d.mem j = _
      rw [mem,if_neg (by omega),if_neg (by omega),rest _ (by omega)]
  obtain ⟨z,hloop,end20,_,_,end22,frame,pairs,tail⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight outputBody) I 7
      (cur := 20) (last := 21) (one := 3) (by decide) (by decide)
      (by omega) space a20 a21 a3 hI hstep
  refine ⟨z,?_,fun k => pairs k k.isLt,tail,frame,end20,end22⟩
  rw [show outputTime n = 5+((7+3)*n^2+2) by unfold outputTime; omega]
  exact .seq hinit hloop

theorem emit_space (hP : 2 ≤ P.factor) : 1+n^2+n^2 < radix P n := by
  have hb : (n+1)^3 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (n^3)]) (hb.trans_lt (radix_lower P n))

theorem exec_emitCells (hP : 2 ≤ P.factor) (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (h0 : s.reg 0 = n)
    (ids : ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) := by
  have space := emit_space (n := n) P hP
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hbase : 1+n*n < radix P n := by rw [← pow_two]; omega
  let a := calculate P X Y tape s outputBaseCode
  have ha : Exec P X Y tape (straight outputBaseCode) s 3 a :=
    straight_exec P X Y outputBaseCode tape s
  have frame (j) (hj : outsideOutput j) : a.reg j = s.reg j := by
    unfold outsideOutput at hj
    simp [a,outputBaseCode,calculate,Prim.eval,Data.write,hj.1,show j ≠ 20 by omega]
  have a0 := (frame 0 (by unfold outsideOutput; decide)).trans h0
  have a20 : a.reg 20 = 1+n^2 := by
    simp (config := {decide := true}) only [a,outputBaseCode,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hbase,pow_two]
  obtain ⟨z,hz,pairs,tail,regs,_⟩ := exec_outputLoop P X Y (dropTape tape 3) a order
    (by omega) (by omega) space a0 a20 ids
  refine ⟨z,?_,pairs,tail,fun j hj => (regs _ hj).trans (frame _ hj)⟩
  rw [show emitTime n = 3 + outputTime n by unfold emitTime outputTime; omega]
  exact .seq ha hz

theorem exec_emit_sorted (hP : 2 ≤ P.factor) (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) ≃ Cell n) (mono : Monotone (fun i => X (order i).1 + Y (order i).2))
    (h0 : s.reg 0 = n)
    (ids : ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧ ∀ pc, sortedOutput X Y (z.atPC pc) := by
  obtain ⟨z,hz,written,_⟩ := exec_emitCells P X Y hP tape s order h0 ids
  exact ⟨z,hz,fun _ => ⟨order,written,mono⟩⟩

end XYSort.RAM
end

-- Solutions.GuardedOutput
section
namespace XYSort.RAM
open Finset
variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a b : Data}
/-- The big-step derivation depends only on the words consumed during it. -/
theorem Exec.replay (h : Exec P X Y tape body s t a) (other : ℕ → Fin (radix P n))
    (he : ∀ i < t, tape i = other i) : Exec P X Y other body s t a := by
  induction h generalizing other with
  | skip => exact .skip
  | prim p => rw [he 0 (by decide)]; exact .prim p
  | seq _ _ first second =>
    exact .seq (first other (fun _ h => he _ (by omega)))
      (second _ (fun i h => he _ (by omega)))
  | ifTrue h _ ih =>
    exact .ifTrue h (ih _ (fun i hi => he _ (by omega)))
  | ifFalse h _ ih =>
    exact .ifFalse h (ih _ (fun i hi => he _ (by omega)))
  | whileFalse h => exact .whileFalse h
  | whileTrue h _ _ ih loop =>
    exact .whileTrue h (ih _ (fun i hi => he _ (by omega))) (loop _ (fun i hi => he _ (by omega)))

/-- Two derivations at the same state and tape agree on runtime and result. -/
theorem Exec.unique (h : Exec P X Y tape body s t a) (h' : Exec P X Y tape body s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | skip => cases h'; exact ⟨rfl,rfl⟩
  | prim => cases h'; exact ⟨rfl,rfl⟩
  | seq _ _ first second =>
    cases h' with
    | seq x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩
  | ifTrue h _ ih =>
    cases h' with
    | ifTrue _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifFalse he _ => exact (he h).elim
  | ifFalse h _ ih =>
    cases h' with
    | ifFalse _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifTrue he _ => exact (h he).elim
  | whileFalse h =>
    cases h' with
    | whileFalse => exact ⟨rfl,rfl⟩
    | whileTrue he _ _ => exact (h he).elim
  | whileTrue h _ _ first second =>
    cases h' with
    | whileFalse he => exact (he h).elim
    | whileTrue _ x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩

/-- The body's only output obligations are the input size and one sorted
permutation encoded as row-major numbers starting at 1+n². -/
def Ready (X Y : Fin n → ℝ) (s : Data) : Prop :=
  s.reg 0 = n ∧ ∃ order : Fin (n^2) ≃ Cell n,
    Monotone (fun i => X (order i).1 + Y (order i).2) ∧
    ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val

theorem guarded_zero {P : Program} (X Y : Fin 0 → ℝ) (tape : ℕ → Fin (radix P 0))
    (body : Cmd) :
    Exec P X Y tape (guardedOutput body) (initial 0) 1 (initial 0) ∧
      ∀ pc, sortedOutput X Y ((initial 0).atPC pc) := by
  refine ⟨.ifTrue (show (initial 0).reg 0 ≤ (initial 0).reg 1 by decide) .skip,?_⟩
  intro pc
  refine ⟨(indexCell 0).symm,fun k => Fin.elim0 k,?_⟩
  intro i
  exact Fin.elim0 i

theorem guarded_positive (hP : 2 ≤ P.factor) (hn : 0 < n)
    (h : Exec P X Y (dropTape tape 1) body (initial n) t s) (ok : Ready X Y s) :
    ∃ z, Exec P X Y tape (guardedOutput body) (initial n) (1+(t+emitTime n)+1) z ∧
      ∀ pc, sortedOutput X Y (z.atPC pc) := by
  obtain ⟨h0,order,mono,ids⟩ := ok
  have hg : ¬(initial n).reg 0 ≤ (initial n).reg 1 := by simpa [initial,start] using hn.ne'
  obtain ⟨z,he,hs⟩ := exec_emit_sorted P X Y hP (dropTape (dropTape tape 1) t) s order mono h0 ids
  exact ⟨z,.ifFalse hg (.seq h he),hs⟩

/-- A body-level certificate. Its tape begins at the body's first instruction,
with the guard word and the output time excluded. -/
def TimedCells (body : Cmd) (factor c d e N : ℕ) : Prop :=
  15 ≤ factor ∧ 2 ≤ N ∧
  let P := (guardedOutput body).program factor
  ∀ (n : ℕ), 0 < n → ∀ (X Y : Fin n → ℝ),
    (∀ tape, ∃ t ≤ d * (n^2 * (Nat.log 2 n + 1)), ∃ z,
      Exec P X Y tape body (initial n) t z ∧ Ready X Y z) ∧
    (N ≤ n → ∃ B : Finset (Words P n (c*budget n)),
      (B.card:ℝ) / Fintype.card (Words P n (c*budget n)) * (n:ℝ)^5 ≤ (e:ℝ) ∧
      ∀ w ∉ B, ∃ t ≤ c*budget n, ∃ z, Exec P X Y (padWords P w) body (initial n) t z)

theorem timedCells_to_timedSort {factor c d e N : ℕ} (h : TimedCells body factor c d e N) :
    TimedSort (guardedOutput body) factor (c+22) (d+22) e N := by
  obtain ⟨hf,hN,all⟩ := h
  let P := (guardedOutput body).program factor
  have hP : 2 ≤ P.factor := (by decide : 2 ≤ 15).trans hf
  refine ⟨hf,hN,?_⟩
  dsimp only
  intro n X Y
  by_cases hn : n = 0
  · subst n
    refine ⟨?_,fun h => (by omega)⟩
    intro tape
    obtain ⟨he,ok⟩ := guarded_zero X Y tape body
    exact ⟨1,by omega,_,he,ok _⟩
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  have hp2 : 1 ≤ n^2 := Nat.one_le_pow _ _ hp
  obtain ⟨slow,fast⟩ := all n hp X Y
  constructor
  · intro tape
    obtain ⟨t,ht,z,hz,ok⟩ := slow (dropTape tape 1)
    obtain ⟨a,ha,hs⟩ := guarded_positive (tape := tape) hP hp hz ok
    refine ⟨_,?_,a,ha,hs _⟩
    have low : n^2 ≤ n^2 * (Nat.log 2 n + 1) := Nat.le_mul_of_pos_right (n^2) (Nat.succ_pos (Nat.log 2 n))
    rw [Nat.add_mul]
    unfold emitTime
    omega
  · intro hlarge
    let T := (c+22)*budget n
    have low : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hT : T = c*budget n + 22*budget n := Nat.add_mul _ _ _
    let slot : Fin (c*budget n) → Fin T := fun i => ⟨1+i.val,by omega⟩
    have inj : Function.Injective slot := by
      intro i j he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    obtain ⟨B,hprob,ok⟩ := fast hlarge
    let bad := univ.filter (fun w : Words P n T => w ∘ slot ∈ B)
    refine ⟨bad,?_,?_⟩
    · exact le_trans (le_of_eq (congrArg (fun p : ℝ => p * (n:ℝ)^5)
        (slots_fraction (radix_pos P n) slot inj B))) hprob
    intro w hw
    obtain ⟨t,ht,z,hz⟩ := ok (w ∘ slot) (fun hb => hw (mem_filter.mpr ⟨mem_univ _,hb⟩))
    have here := hz.replay (dropTape (padWords P w) 1) (by
      intro i hi
      have hi' : i < c*budget n := hi.trans_le ht
      rw [dropTape,padWords,padWords,dif_pos hi',dif_pos (by omega)]
      rfl)
    obtain ⟨_,_,_,other,ready⟩ := slow (dropTape (padWords P w) 1)
    rw [← (here.unique other).2] at ready
    obtain ⟨a,ha,_⟩ := guarded_positive (tape := padWords P w) hP hp here ready
    refine ⟨_,?_,a,ha⟩
    rw [Nat.add_mul]
    unfold emitTime
    omega

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Arr (s : Data) (u : ℕ) (xs : List (Cell n)) : Prop :=
  ∀ i (h : i < xs.length), s.mem (u+i) = (indexCell n xs[i]).val

def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

def MergeRegs (s : Data) (a b d k l : ℕ) : Prop :=
  s.reg 2 = a ∧ s.reg 3 = b ∧ s.reg 4 = k ∧ s.reg 5 = l ∧ s.reg 6 = d ∧ s.reg 8 = k+l

def MergeSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs ys : List (Cell n)) (a b d : ℕ),
    n^2 ≤ radix P n → a+xs.length < radix P n → b+ys.length < radix P n →
    d+(xs.length+ys.length) < radix P n →
    Apart a xs.length d (xs.length+ys.length) → Apart b ys.length d (xs.length+ys.length) →
    Base n s → MergeRegs s a b d xs.length ys.length → Arr s a xs → Arr s b ys →
    ∃ t ≤ 40*(xs.length+ys.length)+2, ∃ z, Exec P X Y tape cmd s t z ∧
      Stable s z 17 ∧ Frame s z d (xs.length+ys.length) ∧
      Arr z d (xs.merge ys (Charged.sumCmp X Y))

def PassRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 18 = a ∧ s.reg 19 = d ∧ s.reg 20 = l ∧ s.reg 21 = w

def Sorted (X Y : Fin n → ℝ) (xs : List (Cell n)) :=
  xs.Pairwise (fun a b => trueRank X Y a ≤ trueRank X Y b)

def Runs (X Y : Fin n → ℝ) (w : ℕ) (xs : List (Cell n)) :=
  ∀ i : ℕ, Sorted X Y ((xs.drop (i*w)).take w)

def PassSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs : List (Cell n)) (a d w : ℕ),
    n^2 ≤ radix P n → a+xs.length < radix P n → d+xs.length < radix P n →
    Apart a xs.length d xs.length → 0 < w → w < radix P n →
    Base n s → PassRegs s a d xs.length w → Arr s a xs → Runs X Y w xs →
    ∃ t ≤ 80*xs.length+2, ∃ z ys, Exec P X Y tape cmd s t z ∧
      Stable s z 21 ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧ Runs X Y (2*w) ys

def SetupSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d m w : ℕ), 0 < m →
    a+m < radix P n → d+m < radix P n → 0 < w → w < radix P n →
    Base n s → PassRegs s a d m w →
    let k := min w m
    let l := min w (m-k)
    ∃ t ≤ 30, ∃ z, Exec P X Y tape cmd s t z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ MergeRegs z a (a+k) d k l ∧
      PassRegs z (a+(k+l)) (d+(k+l)) (m-(k+l)) w

end XYSort.RAM.MS
end

-- Solutions.MergeStepCopy
section
namespace XYSort.RAM.MS
namespace MergeStep
variable {n a b d k l : ℕ}
def Moved (s z : Data) (d : ℕ) (p : Cell n) (a b k l : ℕ) : Prop :=
  Stable s z 17 ∧ (∀ i, z.mem i = if i = d then (indexCell n p).val else s.mem i) ∧
    MergeRegs z a b (d+1) k l

private theorem dec {B x : ℕ} (h : 0 < x) (hb : x < B) : (x+B-1) % B = x-1 := by
  rw [show x+B-1 = B+(x-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem copy_left (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : a+1 < radix P n) (out : d+(k+1+l) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d (k+1) l)
    (head : s.mem a = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 2 4)) s 6 z ∧ Moved s z d x (a+1) b k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (k+1+radix P n-1) % radix P n = k :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+1+l+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 2 4) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 2 by omega,show j ≠ 4 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,ra,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

theorem copy_right (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : b+1 < radix P n) (out : d+(k+(l+1)) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d k (l+1))
    (head : s.mem b = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 3 5)) s 6 z ∧ Moved s z d x a (b+1) k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (l+1+radix P n-1) % radix P n = l :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+(l+1)+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 3 5) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 3 by omega,show j ≠ 5 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,rb,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

end MergeStep
end XYSort.RAM.MS
end

-- Solutions.MergeStepBody
section
namespace XYSort.RAM.MS.MergeStep
variable {n a b d k l : ℕ} {x : Cell n} {xs : List (Cell n)} {s v z : Data}
private theorem split_head (h : Arr s a (x::xs)) :
    s.mem a = (indexCell n x).val ∧ Arr s (a+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  have e := h (i+1) (by simp [hi])
  rw [List.getElem_cons_succ] at e
  simpa only [Nat.add_assoc, Nat.add_comm i 1] using e

private theorem before_compare (hm : v.mem = s.mem)
    (hr : ∀ j, j < 11 ∨ 17 < j → v.reg j = s.reg j)
    (h : Moved v z d x a b k l) : Moved s z d x a b k l :=
  ⟨fun j hj => (h.1 j hj).trans (hr j (by omega)),
    fun i => by rw [h.2.1,hm],h.2.2⟩

/-- The lengths of the unread suffixes sum to one less than the original
length, and their end addresses stay fixed. -/
theorem body (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs ys : List (Cell n)) (a b d : ℕ)
    (pos : 0 < xs.length+ys.length) (space : n^2 ≤ radix P n)
    (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : Arr s a xs) (hy : Arr s b ys) :
    ∃ t ≤ 24, ∃ z x, ∃ (us vs : List (Cell n)) (a' b' : ℕ),
      Exec P X Y tape mergeBody s t z ∧ Moved s z d x a' b' us.length vs.length ∧
      xs.merge ys (Charged.sumCmp X Y) = x :: us.merge vs (Charged.sumCmp X Y) ∧
      us.length+vs.length+1 = xs.length+ys.length ∧
      Arr s a' us ∧ Arr s b' vs ∧ a ≤ a' ∧ b ≤ b' ∧
      a'+us.length = a+xs.length ∧ b'+vs.length = b+ys.length := by
  have zero := base.2.2
  have rk := regs.2.2.1
  have rl := regs.2.2.2.1
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at pos
    | cons y ys =>
      obtain ⟨my,tail⟩ := split_head hy
      simp only [List.length_cons,List.length_nil] at rk hb
      obtain ⟨z,run,post⟩ := copy_right (a:=a) (b:=b) (d:=d) (k:=0) (l:=ys.length)
        P X Y (dropTape tape 1) s y space (by omega) hd base regs my
      exact ⟨7,by decide,z,y,[],ys,a,b+1,.ifTrue (by omega) run,post,by simp,
        by simp,hx,tail,le_rfl,by omega,rfl,by simp only [List.length_cons]; omega⟩
  | cons x xs =>
    obtain ⟨mx,tailx⟩ := split_head hx
    simp only [List.length_cons] at rk ha
    have left : ¬s.reg 4 ≤ s.reg 9 := by omega
    let w := dropTape (dropTape tape 1) 1
    cases ys with
    | nil =>
      simp only [List.length_nil] at rl
      obtain ⟨z,run,post⟩ := copy_left (a:=a) (b:=b) (d:=d) (k:=xs.length) (l:=0)
        P X Y w s x space (by omega) hd base regs mx
      exact ⟨9,by decide,z,x,xs,[],a+1,b,.ifFalse left (.ifTrue (by omega) run),post,
        by simp,by simp,tailx,hy,by omega,le_rfl,by simp only [List.length_cons]; omega,rfl⟩
    | cons y ys =>
      obtain ⟨my,taily⟩ := split_head hy
      simp only [List.length_cons] at rl hb
      have right : ¬s.reg 5 ≤ s.reg 9 := by omega
      obtain ⟨v,compare,mem,reg,_,_,_,order⟩ := exec_compareAt P X Y w s y x 3 2
        (by decide) space base.1 (by rw [regs.2.1,my]) (by rw [regs.1,mx])
      have bv : Base n v :=
        ⟨(reg 0 (by decide)).trans base.1,(reg 1 (by decide)).trans base.2.1,
          (reg 9 (by decide)).trans zero⟩
      have rv : MergeRegs v a b d (xs.length+1) (ys.length+1) := by
        unfold MergeRegs
        rw [reg 2 (by decide),reg 3 (by decide),reg 4 (by decide),reg 5 (by decide),
          reg 6 (by decide),reg 8 (by decide)]
        exact regs
      let w' := dropTape (dropTape w 12) 1
      by_cases lt : trueRank X Y y < trueRank X Y x
      · obtain ⟨z,run,post⟩ := copy_right P X Y w' v y space (by omega) hd bv rv
          (by rw [mem,my])
        have take : v.reg 17 ≤ v.reg 9 := by rw [order.mpr lt]; exact Nat.zero_le _
        have cmp : ¬Charged.sumCmp X Y x y = true := by
          rw [Charged.sumCmp_eq]; simp [lt.not_ge]
        refine ⟨23,by decide,z,y,x::xs,ys,a,b+1,
          .ifFalse left (.ifFalse right (.seq compare (.ifTrue take run))),
          before_compare mem reg post,?_,?_,hx,taily,le_rfl,by omega,rfl,?_⟩
        · rw [List.merge,if_neg cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      · obtain ⟨z,run,post⟩ := copy_left P X Y w' v x space (by omega) hd bv rv
          (by rw [mem,mx])
        have take : ¬v.reg 17 ≤ v.reg 9 := by
          have ne := mt order.mp lt
          rw [bv.2.2]
          omega
        have cmp : Charged.sumCmp X Y x y = true := by
          rw [Charged.sumCmp_eq]; simp [le_of_not_gt lt]
        refine ⟨24,by decide,z,x,xs,y::ys,a+1,b,
          .ifFalse left (.ifFalse right (.seq compare (.ifFalse take run))),
          before_compare mem reg post,?_,?_,tailx,hy,by omega,le_rfl,?_,rfl⟩
        · rw [List.merge,if_pos cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

end XYSort.RAM.MS.MergeStep
end

-- Solutions.MergeLoop
section
namespace XYSort.RAM.MS
variable {n a d k : ℕ} {s z : Data} {xs : List (Cell n)} {x : Cell n}
private theorem after_head (h : Arr s a xs)
    (mem : ∀ i, z.mem i = if i = d then (indexCell n x).val else s.mem i)
    (sep : a + xs.length ≤ d ∨ d < a) : Arr z a xs := by
  intro i hi
  rw [mem,if_neg (by omega)]
  exact h _ hi

private theorem prepend_head (h : Arr z (d+1) xs) (f : Frame s z (d+1) k)
    (head : s.mem d = (indexCell n x).val) : Arr z d (x::xs) := by
  intro i hi
  cases i with
  | zero => exact (f d (.inl (by omega))).trans head
  | succ i =>
    rw [List.getElem_cons_succ,show d+i.succ = d+1+i by omega]
    exact h _ (by simpa using hi)

/-- The loop spends at most 24 instructions on the body, two more on the
loop control at each cell and a final two on exit. It computes List.merge
for arbitrary inputs, including ties and empty runs. -/
theorem merge_correct : MergeSpec mergeCmd := by
  intro n P X Y tape s xs ys a b d space ha hb hd sepA sepB base regs hx hy
  generalize et : xs.length + ys.length = r
  induction r generalizing tape s xs ys a b d with
  | zero =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    have nilX : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have nilY : ys = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨2,by omega,s,.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,?_⟩
    simp [nilX,nilY,Arr]
  | succ r ih =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    obtain ⟨t,cost,v,x,us,vs,a',b',step,⟨stable,mem,regs'⟩,eq,len,hu,hv,pa,pb,ea,eb⟩ :=
      MergeStep.body P X Y (dropTape tape 1) s xs ys a b d (by omega)
        space ha hb hd base regs hx hy
    have bv : Base n v :=
      ⟨(stable 0 (by decide)).trans base.1,(stable 1 (by decide)).trans one,
        (stable 9 (by decide)).trans base.2.2⟩
    unfold Apart at sepA sepB
    have vu := after_head hu mem (by omega)
    have vv := after_head hv mem (by omega)
    obtain ⟨j,jcost,z,loop,keep,frame,output⟩ :=
      ih (dropTape tape (1+t+1)) v us vs a' b' (d+1) (by omega) (by omega)
        (by omega) (by unfold Apart; omega) (by unfold Apart; omega)
        bv regs' vu vv (by omega)
    refine ⟨1+t+1+j,by omega,z,.whileTrue (by omega) step loop,?_,?_,?_⟩
    · exact fun i hi => (keep i hi).trans (stable i hi)
    · intro i hi
      rw [frame i (by omega),mem,if_neg (by omega)]
    · rw [eq]
      exact prepend_head output frame (by rw [mem,if_pos rfl])

end XYSort.RAM.MS
end

-- Solutions.MergeSetup
section
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem takeChunk_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (d w len : ℕ) (hd : d ≠ 20) (space : len < radix P n)
    (zero : s.reg 9 = 0) (width : s.reg 21 = w) (rem : s.reg 20 = len) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape (takeChunk d) s t z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ d → j ≠ 20 → z.reg j = s.reg j) ∧
      z.reg d = min w len ∧ z.reg 20 = len - min w len := by
  have left : ∃ t ≤ 3, ∃ r, Exec P X Y tape
      (.ifLE 21 20 (.bin d .add 21 9) (.bin d .add 20 9)) s t r ∧
      r.mem = s.mem ∧ (∀ j, j ≠ d → r.reg j = s.reg j) ∧ r.reg d = min w len := by
    by_cases h : s.reg 21 ≤ s.reg 20
    · refine ⟨2,by decide,s.write (radix P n) d (s.reg 21 + s.reg 9),
        .ifTrue h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,Nat.mod_eq_of_lt (by omega),width,min_eq_left (by omega)]
    · refine ⟨3,le_rfl,s.write (radix P n) d (s.reg 20 + s.reg 9),
        .ifFalse h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,rem,Nat.mod_eq_of_lt space,min_eq_right (by omega)]
  obtain ⟨t,ht,r,he,hm,keep,val⟩ := left
  let z := r.write (radix P n) 20 (r.reg 20 + radix P n - r.reg d)
  have last : Exec P X Y (dropTape tape t) (.bin 20 .sub 20 d) r 1 z := .prim _
  refine ⟨t+1,by omega,z,.seq he last,hm,?_,?_,?_⟩
  · intro j hj h20
    exact (show z.reg j = r.reg j from if_neg h20).trans (keep j hj)
  · exact (show z.reg d = r.reg d from if_neg hd).trans val
  · change (r.reg 20 + radix P n - r.reg d) % radix P n = _
    rw [keep 20 hd.symm,rem,val,show len + radix P n - min w len =
      radix P n + (len - min w len) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem advance_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (a d k l : ℕ) (ha : a+(k+l) < radix P n) (hd : d+(k+l) < radix P n)
    (h9 : s.reg 9 = 0) (h18 : s.reg 18 = a) (h19 : s.reg 19 = d)
    (h4 : s.reg 4 = k) (h5 : s.reg 5 = l) :
    ∃ z, Exec P X Y tape (straight advanceCode) s 6 z ∧ z.mem = s.mem ∧
      Stable s z 19 ∧ MergeRegs z a (a+k) d k l ∧ z.reg 18 = a+(k+l) ∧
      z.reg 19 = d+(k+l) := by
  have fa : a < radix P n := by omega
  have fb : a+k < radix P n := by omega
  have fd : d < radix P n := by omega
  have fk : k+l < radix P n := by omega
  refine ⟨_,straight_exec P X Y advanceCode tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [advanceCode,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 6 by omega,show j ≠ 8 by omega,
      show j ≠ 18 by omega,show j ≠ 19 by omega,if_false]
  · simp (config := {decide := true}) only [MergeRegs,advanceCode,calculate,Prim.eval,
      Op.eval,Data.write,if_false,if_true,h9,h18,h19,h4,h5,add_zero,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fd,
      Nat.mod_eq_of_lt fk,and_self]

theorem setup_correct : SetupSpec setupCmd := by
  intro n P X Y tape s a d m w _ ha hd _ _ base pass k l
  obtain ⟨h18,h19,h20,h21⟩ := pass
  obtain ⟨t,ht,r,first,rm,rkeep,r4,r20⟩ :=
    takeChunk_exec P X Y tape s 4 w m (by decide) (by omega) base.2.2 h21 h20
  obtain ⟨u,hu,b,second,bm,bkeep,b5,b20⟩ :=
    takeChunk_exec P X Y (dropTape tape t) r 5 w (m-k) (by decide) (by omega)
      ((rkeep 9 (by decide) (by decide)).trans base.2.2)
      ((rkeep 21 (by decide) (by decide)).trans h21) r20
  have keep (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) (h20 : j ≠ 20) : b.reg j = s.reg j :=
    (bkeep j h5 h20).trans (rkeep j h4 h20)
  have short : k+l ≤ m := by unfold l k; omega
  obtain ⟨z,last,zm,zkeep,regs,z18,z19⟩ := advance_exec P X Y
    (dropTape (dropTape tape t) u) b a d k l (by omega) (by omega)
    ((keep 9 (by decide) (by decide) (by decide)).trans base.2.2)
    ((keep 18 (by decide) (by decide) (by decide)).trans h18)
    ((keep 19 (by decide) (by decide) (by decide)).trans h19)
    ((bkeep 4 (by decide) (by decide)).trans r4) b5
  refine ⟨t+(u+6),by omega,z,.seq first (.seq second last),zm.trans (bm.trans rm),?_,
    regs,z18,z19,?_,?_⟩
  · intro j hj
    exact (zkeep j (by omega)).trans (keep j (by omega) (by omega) (by omega))
  · rw [zkeep 20 (by decide),b20,Nat.sub_sub]
  · rw [zkeep 21 (by decide),keep 21 (by decide) (by decide) (by decide),h21]

end XYSort.RAM.MS
end

-- Solutions.MergeRuns
section
namespace XYSort.RAM.MS
variable {n : ℕ} {X Y : Fin n → ℝ} {w : ℕ} {xs ys : List (Cell n)}
theorem Runs.one (X Y : Fin n → ℝ) (xs : List (Cell n)) : Runs X Y 1 xs := by
  intro i
  cases xs.drop (i*1) <;> simp [Sorted]

theorem Runs.sorted (h : Runs X Y w xs) (hw : xs.length ≤ w) : Sorted X Y xs := by
  simpa only [Nat.zero_mul,List.drop_zero,List.take_of_length_le hw] using h 0

theorem Runs.tail (h : Runs X Y w xs) : Runs X Y w ((xs.drop w).drop w) := by
  intro i
  simpa only [List.drop_drop,Nat.add_mul,two_mul,add_comm (i*w)] using h (i+2)

theorem Sorted.merge (h : Sorted X Y xs) (h' : Sorted X Y ys) :
    Sorted X Y (xs.merge ys (Charged.sumCmp X Y)) := by
  have ht : ∀ a b c, Charged.sumCmp X Y a b → Charged.sumCmp X Y b c →
      Charged.sumCmp X Y a c := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hf : ∀ a b, Charged.sumCmp X Y a b || Charged.sumCmp X Y b a := by
    simp only [Charged.sumCmp_eq,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have eq (l : List (Cell n)) :
      l.Pairwise (fun a b => Charged.sumCmp X Y a b = true) ↔ Sorted X Y l := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq,Sorted]
  exact (eq _).mp (List.pairwise_merge ht hf _ _ ((eq xs).mpr h) ((eq ys).mpr h'))

/-- Prepend the merged first two runs to the processed suffix. A short
merge is possible only when the suffix is empty. -/
theorem Runs.cons_merge (h : Runs X Y w xs) (hw : 0 < w)
    (perm : ys.Perm ((xs.drop w).drop w)) (hs : Runs X Y (2*w) ys) :
    let zs := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y) ++ ys
    zs.Perm xs ∧ Runs X Y (2*w) zs := by
  let z := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y)
  have h₁ : Sorted X Y (xs.take w) := by simpa using h 0
  have h₂ : Sorted X Y ((xs.drop w).take w) := by simpa using h 1
  have hz : Sorted X Y z := h₁.merge h₂
  have hzperm : z.Perm (xs.take w ++ (xs.drop w).take w) := List.merge_perm_append _
  have all : (z ++ ys).Perm xs := by
    simpa only [List.append_assoc,List.take_append_drop] using hzperm.append perm
  have cut : (z ++ ys).take (2*w) = z ∧ (z ++ ys).drop (2*w) = ys := by
    have len : z.length = min (2*w) xs.length := by
      rw [hzperm.length_eq,List.length_append,List.length_take,List.length_take,List.length_drop]
      omega
    by_cases long : 2*w ≤ xs.length
    · rw [← (len.trans (min_eq_left long)),List.take_append_length,List.drop_append_length]
      exact ⟨rfl,rfl⟩
    · have hy : ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [perm.length_eq,List.length_drop,List.length_drop]
        omega
      have hh : z.length ≤ 2*w := by omega
      rw [hy,List.append_nil,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]
      exact ⟨rfl,rfl⟩
  refine ⟨all,?_⟩
  change Runs X Y (2*w) (z ++ ys)
  rintro (_|i)
  · rw [Nat.zero_mul,List.drop_zero,cut.1]
    exact hz
  · rw [Nat.succ_mul i (2*w),Nat.add_comm (i*(2*w)),← List.drop_drop,cut.2]
    exact hs i

end XYSort.RAM.MS
end

-- Solutions.MergePass
section
namespace XYSort.RAM.MS
variable {n : ℕ} {s z : Data} {a d k : ℕ} {xs ys : List (Cell n)}
private theorem split_arr (h : Arr s a (xs ++ ys)) :
    Arr s a xs ∧ Arr s (a+xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at hh
  · intro i hi
    have hh := h (xs.length+i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using hh

private theorem join_arr (hx : Arr s a xs) (hy : Arr s (a+xs.length) ys) :
    Arr s a (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    rw [show a+i = a+xs.length+(i-xs.length) by omega]
    exact hy _ (by omega)

private theorem frame_arr (h : Arr s a xs) (fr : Frame s z d k)
    (sep : Apart a xs.length d k) : Arr z a xs := by
  unfold Apart at sep
  intro i hi
  rw [fr _ (by omega)]
  exact h i hi

private theorem base_of_stable {m : ℕ} (hb : Base n s) (hs : Stable s z m) : Base n z :=
  ⟨(hs 0 (by omega)).trans hb.1, (hs 1 (by omega)).trans hb.2.1,
    (hs 9 (by omega)).trans hb.2.2⟩

/-- Process the first two runs, then use the untouched suffix as the input
    to the next iteration. The loop takes at most 80 instructions per word
    plus the final unsuccessful guard and jump. -/
theorem pass_correct {setup merge : Cmd} (hs : SetupSpec setup) (hm : MergeSpec merge) :
    PassSpec (passCmd setup merge) := by
  intro n P X Y tape s xs a d w hn ha hd sep hw hwr hb hr hx hrun
  induction xs using (measure (fun v : List (Cell n) => v.length)).wf.induction
      generalizing tape s a d with
  | h xs ih =>
    have one := hb.2.1
    have rem := hr.2.2.1
    by_cases empty : xs = []
    · subst xs
      simp only [List.length_nil] at rem
      exact ⟨2,by simp,s,[],.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,
        by simp [Arr],List.Perm.refl _,fun i => by simp [Sorted]⟩
    have pos := List.length_pos_iff.mpr empty
    let L := xs.take w
    let R := (xs.drop w).take w
    let T := (xs.drop w).drop w
    let K := L.length + R.length
    have llen : L.length = min w xs.length := List.length_take
    have rlen : R.length = min w (xs.length-L.length) := by
      simp only [R,List.length_take,List.length_drop,llen]
      omega
    have lengths : K + T.length = xs.length := by
      simp only [K,T,List.length_drop,llen,rlen]
      omega
    have nonempty : 0 < K := by unfold K; omega
    have shorter : T.length < xs.length := by omega
    obtain ⟨i,ic,u,init,um,us,ur,up⟩ :=
      hs P X Y (dropTape tape 1) s a d xs.length w pos ha hd hw hwr hb hr
    rw [← llen,← rlen] at ur up
    have ub := base_of_stable hb us
    have ux : Arr u a xs := by intro j hj; rw [um]; exact hx j hj
    have hL : Arr u a (L ++ xs.drop w) := by simpa only [L,List.take_append_drop] using ux
    obtain ⟨left,rest⟩ := split_arr hL
    have hR : Arr u (a+L.length) (R ++ T) := by
      simpa only [R,T,List.take_append_drop] using rest
    obtain ⟨right,tail⟩ := split_arr hR
    unfold Apart at sep
    have split : L.length + R.length = K := rfl
    obtain ⟨j,jc,v,run,vs,vf,vx⟩ :=
      hm P X Y (dropTape (dropTape tape 1) i) u L R a (a+L.length) d hn
        (by omega) (by omega) (by omega) (by unfold Apart; omega)
        (by unfold Apart; omega) ub ur left right
    have vb := base_of_stable ub vs
    have vp : PassRegs v (a+K) (d+K) T.length w := by
      unfold PassRegs at up ⊢
      rw [vs 18 (by omega),vs 19 (by omega),vs 20 (by omega),vs 21 (by omega)]
      omega
    have vt : Arr v (a+K) T := by
      rw [Nat.add_assoc] at tail
      exact frame_arr tail vf (by unfold Apart; omega)
    obtain ⟨k,kc,z,ys,loop,zs,zf,zx,zp,zr⟩ :=
      ih T shorter (dropTape tape (1+(i+j)+1)) v (a+K) (d+K)
        (by omega) (by omega) (by unfold Apart; omega) vb vp vt hrun.tail
    refine ⟨1+(i+j)+1+k,by omega,z,L.merge R (Charged.sumCmp X Y) ++ ys,
      .whileTrue (by omega) (.seq init run) loop,?_,?_,?_,hrun.cons_merge hw zp zr⟩
    · intro x hx'
      exact (zs x hx').trans ((vs x (by omega)).trans (us x hx'))
    · intro x hx'
      rw [zf x (by omega),vf x (by omega),um]
    · apply join_arr
      · exact frame_arr vx zf (by unfold Apart; rw [List.length_merge]; omega)
      · rw [List.length_merge]
        exact zx

end XYSort.RAM.MS
end

-- Solutions.MergeRound
section
namespace XYSort.RAM.MS
variable {n : ℕ} {pass : Cmd} (P : Program) (X Y : Fin n → ℝ)
def RoundRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 22 = a ∧ s.reg 23 = d ∧ s.reg 24 = l ∧ s.reg 25 = w

def Outside (s z : Data) (a d l : ℕ) : Prop :=
  ∀ j, (j < a ∨ a+l ≤ j) → (j < d ∨ d+l ≤ j) → z.mem j = s.mem j

private theorem roundPrep_spec (tape : ℕ → Fin (radix P n)) (s : Data)
    (i j : ℕ) (hi : 21 < i) (hj : 21 < j) (h : Base n s)
    (a d l w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = l) (hw : s.reg 25 = w)
    (sa : a+l < radix P n) (sd : d+l < radix P n) (sw : 2*w < radix P n) :
    ∃ z, Exec P X Y tape (straight (roundPrep i j)) s 4 z ∧ z.mem = s.mem ∧
        Stable s z 21 ∧ PassRegs z a d l w := by
  have ha' : a < radix P n := by omega
  have hd' : d < radix P n := by omega
  have hl' : l < radix P n := by omega
  have hw' : w < radix P n := by omega
  refine ⟨_,straight_exec P X Y (roundPrep i j) tape s,rfl,?_,?_⟩
  · intro k hk
    simp [roundPrep,calculate,Prim.eval,Data.write,show k ≠ 18 by omega,
      show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega]
  · simp [PassRegs,roundPrep,calculate,Prim.eval,Data.write,Op.eval,show j ≠ 18 by omega,
      h.2.2,ha,hd,hl,hw,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hd',
      Nat.mod_eq_of_lt hl',Nat.mod_eq_of_lt hw']

private theorem exec_sweep (hp : PassSpec pass) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (i j : ℕ) (hi : 21 < i) (hj : 21 < j)
    (a d w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = xs.length) (hw : s.reg 25 = w)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 2*w < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (arr : Arr s a xs) (runs : Runs X Y w xs) :
    ∃ t ≤ 80*xs.length+7, ∃ z ys, Exec P X Y tape (sweep pass i j) s t z ∧
      (∀ r, (r < 2 ∨ r = 9 ∨ 21 < r) → r ≠ 25 → z.reg r = s.reg r) ∧
      z.reg 25 = 2*w ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧ Runs X Y (2*w) ys := by
  obtain ⟨u,pre,mem,stable,regs⟩ := roundPrep_spec P X Y tape s i j hi hj h a d _ w ha hd hl hw sa sd sw
  have keep : Base n u := ⟨(stable _ (by decide)).trans h.1,
    (stable _ (by decide)).trans h.2.1,(stable _ (by decide)).trans h.2.2⟩
  have input : Arr u a xs := fun r hr => by rw [mem]; exact arr r hr
  obtain ⟨t,ht,z,ys,exec,st,fr,output,perm,next⟩ :=
    hp P X Y (dropTape tape 4) u xs a d w space sa sd apart pw (by omega) keep regs input runs
  have endw : z.reg 25 = w := (st _ (by decide)).trans ((stable _ (by decide)).trans hw)
  refine ⟨4+(t+1),by omega,_,ys,.seq pre (.seq exec (.prim _)),?_,?_,?_,output,perm,next⟩
  · intro r hr ne
    simp [Prim.eval,Data.write,ne,st r hr,stable r hr]
  · simp [Prim.eval,Data.write,Op.eval,endw,← two_mul,Nat.mod_eq_of_lt sw]
  · intro r hr
    exact (fr r hr).trans (congrFun mem r)

theorem double_correct (hp : PassSpec pass) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*w < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs X Y w xs) :
    ∃ t ≤ 160*xs.length+14, ∃ z ys, Exec P X Y tape (doubleSweep pass) s t z ∧
      Stable s z 25 ∧ RoundRegs z a d xs.length (4*w) ∧ Outside s z a d xs.length ∧
      Arr z a ys ∧ ys.Perm xs ∧ Runs X Y (4*w) ys := by
  obtain ⟨ha,hd,hl,hw⟩ := reg
  obtain ⟨t,ht,u,ys,e,st,uw,frame,out,perm,next⟩ :=
    exec_sweep P X Y hp tape s xs 22 23 (by decide) (by decide) a d w ha hd hl hw
      space sa sd (by omega) apart pw h arr runs
  have base : Base n u := ⟨(st _ (by decide) (by decide)).trans h.1,
    (st _ (by decide) (by decide)).trans h.2.1,(st _ (by decide) (by decide)).trans h.2.2⟩
  have len := perm.length_eq
  obtain ⟨k,hk,z,vs,e',st',zw,frame',out',perm',next'⟩ :=
    exec_sweep P X Y hp (dropTape tape t) u ys 23 22 (by decide) (by decide) d a (2*w)
      ((st _ (by decide) (by decide)).trans hd) ((st _ (by decide) (by decide)).trans ha)
      ((st _ (by decide) (by decide)).trans (hl.trans len.symm)) uw space
      (by omega) (by omega) (by omega) (by unfold Apart at *; omega) (by omega) base out next
  rw [len] at frame'
  rw [show 2*(2*w) = 4*w by omega] at zw next'
  have same : ∀ r, (r < 2 ∨ r = 9 ∨ 21 < r) → r ≠ 25 → z.reg r = s.reg r :=
    fun r hr ne => (st' r hr ne).trans (st r hr ne)
  exact ⟨t+k,by omega,z,vs,.seq e e',fun r hr => same r (by omega) (by omega),
    ⟨(same _ (by decide) (by decide)).trans ha,(same _ (by decide) (by decide)).trans hd,
      (same _ (by decide) (by decide)).trans hl,zw⟩,
    fun i ia id => (frame' i ia).trans (frame i id),out',perm'.trans perm,next'⟩

end XYSort.RAM.MS
end

-- Solutions.MergeFill
section
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
private def FillRegs (n : ℕ) (a : Data) : Prop :=
  Base n a ∧ a.reg 22 = 1+n^2 ∧ a.reg 23 = 1+2*n^2 ∧ a.reg 24 = n^2 ∧ a.reg 25 = 1

private theorem fill_setup (hn : 0 < n^2) (space : 1+n^2+n^2 < radix P n)
    (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (straight fillSetup) s 8 z ∧
      FillRegs n z ∧ z.reg 26 = 0 ∧ z.reg 27 = n^2-1 := by
  have hone : 1 < radix P n := by omega
  have hsquare : n^2 < radix P n := by omega
  have hbase : 1+n^2 < radix P n := by omega
  have hsub : (n^2+radix P n-1) % radix P n = n^2-1 := by
    rw [show n^2+radix P n-1 = radix P n+(n^2-1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y fillSetup tape s,?_⟩
  simp (config := {decide := true}) only [FillRegs, Base, fillSetup, calculate, Prim.eval,
    Data.write, Op.eval, if_true, if_false, h0, ← pow_two, Nat.mod_eq_of_lt hone,
    Nat.mod_eq_of_lt hsquare, Nat.mod_eq_of_lt hbase, Nat.mod_eq_of_lt space, hsub,
    Nat.zero_mod, and_self, true_and, and_true]
  omega

/-- All n² identifiers are written once, without assumptions on initial memory
or on registers other than the input size. The exact cost is 5n²+10 steps. -/
theorem fill_correct (hn : 0 < n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) :
    ∃ t ≤ 30*n^2, ∃ z, Exec P X Y tape fillCmd s t z ∧ Base n z ∧
      z.reg 22 = 1+n^2 ∧ z.reg 23 = 1+2*n^2 ∧ z.reg 24 = n^2 ∧ z.reg 25 = 1 ∧
      Arr z (1+n^2) (List.ofFn (indexCell n).symm) := by
  have space := emit_space (n := n) P (by omega)
  have hn2 : 0 < n^2 := Nat.pow_pos hn
  obtain ⟨a,init,regs,a26,a27⟩ := fill_setup P X Y tape s hn2 space h0
  let I := fun (i : ℕ) (b : Data) => FillRegs n b ∧ ∀ j < i, b.mem (1+n^2+j) = j
  have hI : I 0 a := ⟨regs,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < n^2) (b : Data) (w : ℕ → Fin (radix P n))
      (b26 : b.reg 26 = 0+i) (b27 : b.reg 27 = 0+n^2-1) (b1 : b.reg 1 = 1)
      (inv : I i b) :
      ∃ d, Exec P X Y w (straight fillBody) b 2 d ∧
        d.reg 26 = 0+i ∧ d.reg 27 = 0+n^2-1 ∧ d.reg 1 = 1 ∧
        I (i+1) (d.write (radix P n) 26 (0+i+1)) := by
    obtain ⟨hb,prev⟩ := inv
    have fits : 1+n^2+i < radix P n := by omega
    refine ⟨_,straight_exec P X Y fillBody w b,b26,b27,b1,hb,?_⟩
    intro j hj
    simp (config := {decide := true}) only [fillBody,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,hb.2.1,b26,Nat.zero_add,Nat.mod_eq_of_lt fits]
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
    · rw [if_neg (by omega),prev j (by omega)]
  obtain ⟨z,loop,_,_,_,⟨base,r22,r23,r24,r25⟩,ids⟩ :=
    exec_range P X Y (dropTape tape 8) a (straight fillBody) I 2
      (cur := 26) (last := 27) (one := 1) (base := 0) (m := n^2)
      (by decide) (by decide) (by omega) (by omega) a26 (by omega) regs.1.2.1 hI step
  refine ⟨8+((2+3)*n^2+2),by omega,z,.seq init loop,base,r22,r23,r24,r25,?_⟩
  intro i hi
  rw [List.getElem_ofFn,Equiv.apply_symm_apply]
  exact ids i (by simpa using hi)

end XYSort.RAM.MS
end

-- Solutions.ReadyList
section
namespace XYSort.RAM.MS
variable {n : ℕ}
/-- Strict increase in the tie-broken rank ensures that n² stored cells
enumerate the entire grid and their real sums are nondecreasing. -/
theorem ready_of_f (X Y : Fin n → ℝ) (s : Data) (h0 : s.reg 0 = n)
    (f : Fin (n^2) → Cell n) (strict : StrictMono (trueRank X Y ∘ f))
    (mem : ∀ i, s.mem (1+n^2+i.val) = (indexCell n (f i)).val) : Ready X Y s := by
  have inj : Function.Injective f := fun _ _ h => strict.injective (congrArg (trueRank X Y) h)
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,Fintype.card_congr (indexCell n).symm⟩
  refine ⟨h0,Equiv.ofBijective f bij,?_,mem⟩
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · subst j
    exact le_rfl
  rcases (trueRank_lt_iff X Y (f i) (f j)).mp (strict h) with low|tie
  · exact low.le
  · exact tie.1.le

/-- A sorted permutation of the row-major enumeration is ready for emission. -/
theorem ready_of_sort (X Y : Fin n → ℝ) (s : Data) (xs : List (Cell n)) (h0 : s.reg 0 = n)
    (arr : Arr s (1+n^2) xs) (perm : xs.Perm (List.ofFn (indexCell n).symm))
    (sort : Sorted X Y xs) : Ready X Y s := by
  have len : xs.length = n^2 := perm.length_eq.trans List.length_ofFn
  have nd : xs.Nodup := perm.nodup_iff.mpr
    (List.nodup_ofFn_ofInjective (indexCell n).symm.injective)
  have strict : xs.Pairwise (fun a b => trueRank X Y a < trueRank X Y b) := by
    unfold Sorted at sort
    apply (sort.and nd).imp
    intro a b h
    exact lt_of_le_of_ne h.1 ((trueRank_inj X Y).ne h.2)
  let f := fun i : Fin (n^2) => xs.get (Fin.cast len.symm i)
  apply ready_of_f X Y s h0 f
  · intro i j h
    exact List.pairwise_iff_get.mp strict _ _ ((Fin.cast_lt_cast len.symm).mpr h)
  · intro i
    exact arr i.val (Fin.cast len.symm i).isLt

end XYSort.RAM.MS
end

-- Solutions.RAMSort
section
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem pass_spec : PassSpec pass := pass_correct setup_correct merge_correct

private theorem sort_aux (k : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs X Y w xs) (remaining : xs.length < 2^k*w) :
    ∃ t ≤ (160*xs.length+16)*k+2, ∃ z ys, Exec P X Y tape sort s t z ∧
      Stable s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted X Y ys := by
  induction k generalizing w s xs tape with
  | zero =>
    rw [pow_zero,one_mul] at remaining
    have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; omega
    exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
      arr,.refl _,runs.sorted remaining.le⟩
  | succ k ih =>
    by_cases more : w ≤ xs.length
    · have go : s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      obtain ⟨t,ht,u,ys,e,st,r,fr,out,perm,next⟩ := double_correct P X Y pass_spec (dropTape tape 1)
        s xs a d w space sa sd (by omega) apart pw h reg arr runs
      have len := perm.length_eq
      have base : Base n u := ⟨(st _ (by decide)).trans h.1,
        (st _ (by decide)).trans h.2.1,(st _ (by decide)).trans h.2.2⟩
      have rem : ys.length < 2^k*(4*w) := by
        rw [len]
        rw [pow_succ,Nat.mul_assoc] at remaining
        exact remaining.trans_le (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨v,hv,z,zs,exec,stable,frame,f,prm,done⟩ :=
        ih (dropTape tape (1+t+1)) u ys (4*w) (by rwa [len]) (by rwa [len]) (by rwa [len])
          (by rwa [len]) (by omega) base (by rwa [len]) out next rem
      rw [len] at frame hv
      refine ⟨1+t+1+v,?_,z,zs,.whileTrue go e exec,fun i hi => (stable i hi).trans (st i hi),
        fun i ia id => (frame i ia id).trans (fr i ia id),f,prm.trans perm,done⟩
      rw [Nat.mul_succ]
      omega
    · have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
        arr,.refl _,runs.sorted (by omega)⟩

theorem sort_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (h : Base n s) (reg : RoundRegs s a d xs.length 1)
    (arr : Arr s a xs) :
    ∃ t ≤ (160*xs.length+16)*(Nat.log 2 xs.length+1)+2, ∃ z ys, Exec P X Y tape sort s t z ∧
      Stable s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted X Y ys := by
  exact sort_aux P X Y _ tape s xs a d 1 space sa sd sw apart (by decide) h reg arr
    (Runs.one _ _ _) (by rw [mul_one]; exact Nat.lt_pow_succ_log_self (by decide) _)

theorem space_four (hn : 0 < n) (hf : 15 ≤ P.factor) : 4*n^2 < radix P n := by
  have h : 4 ≤ (n+1)^2 := by nlinarith
  calc
    _ ≤ (n+1)^2*(n+1)^2 := Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
    _ = (n+1)^4 := by ring
    _ ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ < _ := radix_lower P n

/-- On every tape, from arbitrary memory and scratch registers, list all
cells in row-major order, sort, and prepare for output. -/
theorem fallback_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) :
    ∃ t ≤ 400*(n^2*(Nat.log 2 n+1)), ∃ z, Exec P X Y tape fallback s t z ∧ Ready X Y z := by
  have sz : 0 < n^2 := by positivity
  obtain ⟨t,ht,u,fill,base,a,d,l,w,arr⟩ := fill_correct P X Y tape s hn hf h0
  let xs := List.ofFn (indexCell n).symm
  have len : xs.length = n^2 := List.length_ofFn
  have space := space_four P hn hf
  have reg : RoundRegs u (1+n^2) (1+2*n^2) xs.length 1 := ⟨a,d,l.trans len.symm,w⟩
  obtain ⟨v,hv,z,ys,exec,stable,_,out,perm,sorted⟩ :=
    sort_correct P X Y (dropTape tape t) u xs (1+n^2) (1+2*n^2)
      (by omega) (by omega) (by omega) (by omega) (by unfold Apart; omega) base reg arr
  refine ⟨t+v,?_,z,.seq fill exec,ready_of_sort X Y z ys
    ((stable _ (by decide)).trans base.1) out perm sorted⟩
  rw [len] at hv
  have lg : Nat.log 2 (n^2) < (Nat.log 2 n+1)*2 := by
    apply Nat.log_lt_of_lt_pow sz.ne'
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  have time := Nat.mul_le_mul (show 160*n^2+16 ≤ 176*n^2 by omega) (show Nat.log 2 (n^2)+1 ≤ (Nat.log 2 n+1)*2 from lg)
  rw [show 176*n^2*((Nat.log 2 n+1)*2) = 352*(n^2*(Nat.log 2 n+1)) by ring] at time
  have large : n^2 ≤ n^2*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right (n^2) (Nat.succ_pos (Nat.log 2 n))
  omega

end XYSort.RAM.MS
end

-- Solutions.Clocked
section
namespace XYSort.RAM
def clockCost (cmd : Cmd) : ℕ := (clock cmd).size

private theorem clock_chain {a b c U V t u : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (ht : t ≤ U*(a-b+1)) (hu : u ≤ V*(b-c+1)) :
    t+u ≤ (U+V)*(a-c+1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ (by omega)))
    (hu.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem clock_add {a b U V t : ℕ} (hs : U+2 ≤ V) (ht : t ≤ U*(a-b+1)) :
    t+2 ≤ V*(a-b+1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  rw [Nat.add_mul]
  omega

private theorem clock_step {a b c K t u : ℕ} (hab : b < a) (hbc : c ≤ b)
    (ht : t ≤ K*(a-1-b+1)) (hu : u ≤ (K+7)*(b-c+1)) :
    1+(1+(1+t))+1+u ≤ (K+7)*(a-c+1) := by
  rw [show a-c+1 = (a-b)+(b-c+1) by omega, Nat.mul_add, Nat.add_mul]
  rw [show a-1-b+1 = a-b by omega] at ht
  omega

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private def CoreBound (cmd : Cmd) : Prop :=
  ∀ (s : Data) (w : ℕ → Fin (radix P n)), s.reg 42 = 1 → s.reg 41 + 1 < radix P n →
    ∃ t z, Exec P X Y w cmd s t z ∧ z.reg 40 = s.reg 40 ∧ z.reg 41 ≤ s.reg 41 ∧
      z.reg 42 = 1 ∧ t ≤ cmd.size * (s.reg 41 - z.reg 41 + 1)

private theorem clock_prim (p : Prim) (hp : p.clockSafe = true) :
    CoreBound P X Y (.prim p) := by
  intro s w h1 _
  have keep (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
      (p.eval P X Y s (w 0)).reg j = s.reg j := by
    cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at hp ⊢ <;>
      omega
  refine ⟨1,_,.prim p,keep 40 (by decide),(keep 41 (by decide)).le,
    (keep 42 (by decide)).trans h1,?_⟩
  simp [Cmd.size,keep 41 (by decide)]

private theorem clock_loop (x y : ℕ) (body : Cmd) (hb : CoreBound P X Y body)
    (s : Data) (w : ℕ → Fin (radix P n)) (h1 : s.reg 42 = 1)
    (space : s.reg 41+1 < radix P n) :
    ∃ t z, Exec P X Y w (clockLoop x y body) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ t ≤ (body.size+7) * (s.reg 41 - z.reg 41 + 1) := by
  generalize hd : s.reg 41 = d
  induction d using Nat.strong_induction_on generalizing s w with
  | h d ih =>
    subst d
    by_cases hg : s.reg 42 ≤ s.reg 41
    · by_cases orig : s.reg x ≤ s.reg y
      · let a := s.write (radix P n) 41 (s.reg 41+radix P n-s.reg 42)
        have spend : a.reg 41 = s.reg 41 - 1 := by
          change (s.reg 41+radix P n-s.reg 42) % radix P n = _
          rw [show s.reg 41+radix P n-s.reg 42 = radix P n+(s.reg 41-1) by omega,
            Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        have dec : Exec P X Y (dropTape (dropTape w 1) 1) (.bin 41 .sub 41 42) s 1 a := .prim _
        obtain ⟨t,b,he,b40,b41,b42,ht⟩ :=
          hb a (dropTape (dropTape (dropTape w 1) 1) 1) h1 (by omega)
        have less : b.reg 41 < s.reg 41 := by omega
        obtain ⟨u,z,loop,z40,z41,hu⟩ := ih _ less b
          (dropTape w (1+(1+(1+t))+1)) b42 (by omega) rfl
        rw [spend] at ht
        exact ⟨_,z,.whileTrue hg (.ifTrue orig (.seq dec he)) loop,
          z40.trans b40, z41.trans less.le, clock_step less z41 ht hu⟩
      · let a := s.write (radix P n) 42 (s.reg 41+s.reg 42)
        have exit : ¬ a.reg 42 ≤ a.reg 41 := by
          change ¬ (s.reg 41+s.reg 42) % radix P n ≤ s.reg 41
          rw [h1,Nat.mod_eq_of_lt space]
          omega
        refine ⟨7,a,.whileTrue hg (.ifFalse orig (.prim (.bin 42 .add 41 42))) (.whileFalse exit),
          rfl,le_rfl,?_⟩
        change 7 ≤ (body.size+7)*(s.reg 41-s.reg 41+1)
        simp
    · exact ⟨2,s,.whileFalse hg,rfl,le_rfl,by simp⟩

private theorem clock_core (cmd : Cmd) (safe : ClockSafe cmd) :
    CoreBound P X Y (clockCore cmd) := by
  induction cmd with
  | skip =>
    intro s w h1 _
    exact ⟨_,s,.skip,rfl,le_rfl,h1,Nat.zero_le _⟩
  | prim p => exact clock_prim P X Y p safe
  | seq a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    obtain ⟨t,b',hb,b40,b41,b42,ht⟩ := ia safe.1 s w h1 space
    obtain ⟨u,z,hz,z40,z41,z42,hu⟩ := ib safe.2 b' (dropTape w t) b42 (by omega)
    exact ⟨_,z,.seq hb hz,z40.trans b40,z41.trans b41,z42,clock_chain b41 z41 ht hu⟩
  | ifLE x y a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    by_cases hg : s.reg x ≤ s.reg y
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ia safe.1 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifTrue hg hz,z40,z41,z42,le_trans (by omega : 1+t ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ib safe.2 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifFalse hg hz,z40,z41,z42,le_trans (by omega : 1+t+1 ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
  | whileLE x y a ih =>
    intro s w h1 space
    obtain ⟨t,z,hz,z40,z41,ht⟩ := clock_loop P X Y x y (clockCore a) (ih safe) s w h1 space
    let r := z.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape w t) (.const 42 1) z 1 r := .prim _
    refine ⟨_,r,.seq hz reset,z40,z41,Nat.mod_eq_of_lt (by omega),?_⟩
    have he : (clockCore (.whileLE x y a)).size = (clockCore a).size + 7 + 1 := by
      simp only [clockCore,clockLoop,Cmd.size,Cmd.const,Cmd.bin]
      omega
    rw [he]
    exact clock_chain z41 (le_refl (z.reg 41)) ht (by simp)

theorem exec_clock_full (tape : ℕ → Fin (radix P n)) (s : Data) (cmd : Cmd)
    (safe : ClockSafe cmd) (space : s.reg 41 + 1 < radix P n) :
    ∃ t z, Exec P X Y tape (clock cmd) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ z.reg 42 = 1 ∧ t ≤ clockCost cmd * (s.reg 41 - z.reg 41 + 1) := by
  let a := s.write (radix P n) 42 1
  have init : Exec P X Y tape (.const 42 1) s 1 a := .prim _
  obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := clock_core P X Y cmd safe a (dropTape tape 1)
    (Nat.mod_eq_of_lt (by omega)) space
  refine ⟨_,z,.seq init hz,z40,z41,z42,?_⟩
  exact clock_chain (le_refl (s.reg 41)) z41 (by simp : 1 ≤ 1*(s.reg 41-s.reg 41+1)) ht

theorem exec_clockReload (tape : ℕ → Fin (radix P n)) (s : Data) (cmd : Cmd)
    (safe : ClockSafe cmd) (space : s.reg 41 + 1 < radix P n) (backup : s.reg 40 = n) :
    ∃ t z, Exec P X Y tape (clockReload cmd) s t z ∧ z.reg 0 = n ∧ z.reg 40 = n ∧
      z.reg 41 ≤ s.reg 41 ∧ t ≤ (clockCost cmd + 1) * (s.reg 41 - z.reg 41 + 1) := by
  obtain ⟨t,b,hb,b40,b41,b42,ht⟩ := exec_clock_full P X Y tape s cmd safe space
  let z := b.write (radix P n) 0 (b.reg 40 * b.reg 42)
  have reload : Exec P X Y (dropTape tape t) (.bin 0 .mul 40 42) b 1 z := .prim _
  refine ⟨_,z,.seq hb reload,?_,b40.trans backup,b41,?_⟩
  · change (b.reg 40 * b.reg 42) % radix P n = n
    rw [b40,backup,b42,Nat.mul_one,Nat.mod_eq_of_lt (input_fits P)]
  · exact clock_chain b41 (le_refl (b.reg 41)) ht (by simp)

end XYSort.RAM
end

-- Solutions.ClockSim
section
namespace XYSort.RAM
/-- The source and instrumented states agree on ordinary registers and memory. -/
structure ClockAgree (s a : Data) : Prop where
  mem : a.mem = s.mem
  reg : ∀ j, clockOrdinary j = true → a.reg j = s.reg j

variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ} {s a b z : Data}
  {tape : ℕ → Fin (radix P n)} {cmd : Cmd}
theorem ClockAgree.refl (s : Data) : ClockAgree s s := ⟨rfl,fun _ _ => rfl⟩

theorem ClockAgree.protected_write (h : ClockAgree s a) {j : ℕ}
    (hj : clockOrdinary j = false) (B v : ℕ) : ClockAgree s (a.write B j v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  have ne : i ≠ j := by rintro rfl; simp [hi] at hj
  exact (show (a.write B j v).reg i = a.reg i from if_neg ne).trans (h.reg i hi)

theorem ClockAgree.write (h : ClockAgree s a) (B d v : ℕ) :
    ClockAgree (s.write B d v) (a.write B d v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  simp [Data.write,h.reg i hi]

private theorem ClockAgree.readSum_eq (h : ClockAgree s a) (X Y : Fin n → ℝ)
    {l : List (Bool × ℕ)} (hl : l.all (fun p => clockOrdinary p.2) = true) :
    readSum X Y (a.atPC 0) l = readSum X Y (s.atPC 0) l := by
  unfold readSum
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨side,j⟩ hj
  simp only [Data.atPC,h.reg j (List.all_eq_true.mp hl (side,j) hj)]
  rfl

private theorem ClockAgree.eval (h : ClockAgree s a) (X Y : Fin n → ℝ)
    (p : Prim) (det : p.clockDeterministic = true) (v w : Fin (radix P n)) :
    ClockAgree (p.eval P X Y s v) (p.eval P X Y a w) := by
  cases p with
  | const d i => exact h.write _ _ _
  | bin d op i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.reg i hi,h.reg j hj]
    exact h.write _ _ _
  | load d i =>
    simp only [Prim.eval,h.mem,h.reg i det]
    exact h.write _ _ _
  | store i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    exact ⟨by simp only [Prim.eval,Data.store,h.mem,h.reg i hi,h.reg j hj],h.reg⟩
  | random d => cases det
  | query d l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.readSum_eq X Y hl,h.readSum_eq X Y hr]
    exact h.write _ _ _

private theorem clock_preserves (p : Prim) (safe : p.clockSafe = true)
    (X Y : Fin n → ℝ) (a : Data) (w : Fin (radix P n))
    (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
    (p.eval P X Y a w).reg j = a.reg j := by
  cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at safe ⊢ <;> omega

private theorem prepend_loop {x y : ℕ} {body post : Cmd}
    (guard : s.reg x ≤ s.reg y)
    (step : Exec P X Y (dropTape tape 1) body s t b)
    (tail : Exec P X Y (dropTape tape (1+t+1)) (.seq (.whileLE x y body) post) b u z) :
    ∃ v, Exec P X Y tape (.seq (.whileLE x y body) post) s v z := by
  have drops (i j : ℕ) : dropTape (dropTape tape i) j = dropTape tape (i+j) := by
    funext k
    simp only [dropTape,Nat.add_assoc]
  cases tail with
  | seq loop reset =>
    rw [drops] at reset
    exact ⟨_,.seq (.whileTrue guard step loop) reset⟩

/-- Simulation invariant. At most the original runtime in fuel can be
spent, so each suffix in the source derivation still has sufficient fuel. -/
theorem Exec.clock_core_sim (e : Exec P X Y tape cmd s t z)
    (safe : ClockSafe cmd) (det : ClockDeterministic cmd)
    (h : ClockAgree s a) (one : a.reg 42 = 1) (fuel : t ≤ a.reg 41)
    (space : a.reg 41 + 1 < radix P n) (other : ℕ → Fin (radix P n)) :
    ∃ u y, Exec P X Y other (clockCore cmd) a u y ∧ ClockAgree z y ∧
      y.reg 40 = a.reg 40 ∧ y.reg 42 = 1 ∧ y.reg 41 ≤ a.reg 41 ∧
      a.reg 41 ≤ y.reg 41+t := by
  induction e generalizing a other with
  | skip => exact ⟨_,a,.skip,h,rfl,one,le_rfl,le_rfl⟩
  | @prim tape s p =>
    have keep := clock_preserves p safe X Y a (other 0)
    exact ⟨_,_,.prim p,h.eval X Y p det (tape 0) (other 0),keep 40 (by decide),
      (keep 42 (by decide)).trans one,(keep 41 (by decide)).le,
      (keep 41 (by decide)).symm.le.trans (Nat.le_add_right _ _)⟩
  | seq _ _ ia ib =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    obtain ⟨da,db⟩ := Bool.and_eq_true _ _ |>.mp det
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ := ia sa da h one (by omega) space other
    obtain ⟨u,y,hy,out,y40,y42,y41,ylo⟩ :=
      ib sb db agree b42 (by omega) (by omega) (dropTape other t)
    exact ⟨_,y,.seq hb hy,out,y40.trans b40,y42,y41.trans b41,by omega⟩
  | @ifTrue _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨sa,_⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,da,_⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sa da h one (by omega) space (dropTape other 1)
    have g : a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifTrue g hb,out,b40,b42,b41,by omega⟩
  | @ifFalse _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨_,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,_,db⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sb db h one (by omega) space (dropTape other 1)
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifFalse g hb,out,b40,b42,b41,by omega⟩
  | @whileFalse _ x y _ body guard =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x det.1.1,h.reg y det.1.2]; exact guard
    let b := a.write (radix P n) 42 (a.reg 41+a.reg 42)
    have exit : ¬ b.reg 42 ≤ b.reg 41 := by
      change ¬ (a.reg 41+a.reg 42) % radix P n ≤ a.reg 41
      rw [one,Nat.mod_eq_of_lt space]
      omega
    have loop : Exec P X Y other (clockLoop x y (clockCore body)) a 7 b :=
      .whileTrue (by omega) (.ifFalse g (.prim (.bin 42 .add 41 42))) (.whileFalse exit)
    have agree : ClockAgree _ b := h.protected_write (j := 42) rfl _ _
    let r := b.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape other 7) (.const 42 1) b 1 r := .prim _
    exact ⟨_,r,.seq loop reset,agree.protected_write (j := 42) rfl _ _,rfl,
      Nat.mod_eq_of_lt (by omega),le_rfl,Nat.le_add_right _ _⟩
  | @whileTrue _ x y body _ _ _ _ _ guard _ _ first rest =>
    have parts := det
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at parts
    have g : a.reg x ≤ a.reg y := by rw [h.reg x parts.1.1,h.reg y parts.1.2]; exact guard
    let d := a.write (radix P n) 41 (a.reg 41+radix P n-a.reg 42)
    have spend : d.reg 41 = a.reg 41-1 := by
      change (a.reg 41+radix P n-a.reg 42) % radix P n = _
      rw [show a.reg 41+radix P n-a.reg 42 = radix P n+(a.reg 41-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    have hd : ClockAgree _ d := h.protected_write (j := 41) rfl _ _
    have dec : Exec P X Y (dropTape (dropTape other 1) 1) (.bin 41 .sub 41 42) a 1 d := .prim _
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ :=
      first safe parts.2 hd one (by omega) (by omega) (dropTape (dropTape (dropTape other 1) 1) 1)
    obtain ⟨u,r,hr,out,r40,r42,r41,rlo⟩ := rest safe det agree b42 (by omega) (by omega)
      (dropTape other (1+(1+(1+t))+1))
    obtain ⟨v,hv⟩ := prepend_loop (x := 42) (y := 41) (tape := other) (s := a)
      (body := .ifLE x y (.seq (.bin 41 .sub 41 42) (clockCore body)) (.bin 42 .add 41 42))
      (post := .const 42 1) (by omega) (.ifTrue g (.seq dec hb)) hr
    exact ⟨v,r,hv,out,r40.trans b40,r42,by omega,by omega⟩

end XYSort.RAM
end

-- Solutions.CountInterface
section
namespace XYSort.RAM.Count
open Finset
def At (s : Data) (a : ℕ) (xs : List ℕ) := ∀ i (h : i < xs.length), s.mem (a+i) = xs[i]

def Table (s : Data) (d K : ℕ) (c : ℕ → ℕ) := ∀ i < K, s.mem (d+i) = c i

def Keys (s : Data) (e : ℕ) (k : ℕ → ℕ) (xs : List ℕ) :=
  ∀ x ∈ xs, s.mem (e+x) = k x

def Regs (s : Data) (a d m K e w b : ℕ) :=
  s.reg 22 = a ∧ s.reg 23 = d ∧ s.reg 24 = m ∧ s.reg 25 = K ∧
  s.reg 26 = e ∧ s.reg 27 = w ∧ s.reg 28 = b

def digit (k : ℕ → ℕ) (w K x : ℕ) := (k x / w) % K

def hits (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) := (xs.filter fun x => f x == i).length

def ClearSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (d K : ℕ), d+K < radix P n → 0 < K →
    MS.Base n s → s.reg 23 = d → s.reg 25 = K →
    ∃ t ≤ 30*(K+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (fun _ => 0)

def PrefixSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (d K b m : ℕ) (c : ℕ → ℕ),
    d+K < radix P n → b+m < radix P n → 0 < K →
    MS.Base n s → s.reg 23 = d → s.reg 25 = K → s.reg 28 = b →
    Table s d K c → (∑ i ∈ range K, c i) = m →
    ∃ t ≤ 30*(K+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (fun i => b+∑ j ∈ range i, c j)

def CountSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → 0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b →
    At s a xs → Keys s e k xs → Table s d K (fun _ => 0) →
    ∃ t ≤ 40*(xs.length+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (hits xs (digit k w K))

def bins (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ) :=
  (List.range K).flatMap fun i => xs.filter (fun x => f x == i)

def pos (xs : List ℕ) (f : ℕ → ℕ) (i : Fin xs.length) :=
  (∑ j ∈ range (f xs[i]), hits xs f j) + hits (xs.take i.val) f (f xs[i])

def ScatterSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs ys : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    let f := digit k w K
    Table s d K (fun i => b+∑ j ∈ range i, hits xs f j) →
    ys.length = xs.length → Function.Injective (pos xs f) →
    (∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i]) →
    ∃ t ≤ 50*(xs.length+1), ∃ z, Exec P X Y tape cmd s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧ At z b ys

def DigitSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    ∃ t ≤ 100*(xs.length+K+2), ∃ z, Exec P X Y tape cmd s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧
      At z b (bins xs (digit k w K) K)

end XYSort.RAM.Count
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.StableBins
section
namespace XYSort.RAM.Count
open Finset
variable (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ)
theorem bins_succ :
    bins xs f (K+1) = bins xs f K ++ xs.filter (fun x => f x == K) := by
  simp [bins,List.range_succ]

theorem bins_length : (bins xs f K).length = ∑ j ∈ range K, hits xs f j := by
  induction K with
  | zero => simp [bins]
  | succ K ih => rw [bins_succ,List.length_append,ih,sum_range_succ]; rfl

/-- The first K buckets contain exactly the entries with key below K,
including every occurrence when the list has repeated entries. -/
theorem bins_perm_filter :
    (bins xs f K).Perm (xs.filter fun x => decide (f x < K)) := by
  induction K with
  | zero => simp [bins]
  | succ K ih =>
    rw [bins_succ]
    apply (ih.append_right _).trans
    have hp := List.filter_append_perm (fun x => decide (f x < K))
      (xs.filter fun x => decide (f x < K+1))
    have low : (fun x => decide (f x < K) && decide (f x < K+1)) =
        (fun x => decide (f x < K)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    have eq : (fun x => !decide (f x < K) && decide (f x < K+1)) =
        (fun x => f x == K) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simpa only [List.filter_filter, low, eq] using hp

private theorem filter_at_pos (i : Fin xs.length) :
    (xs.filter (fun x => f x == f xs[i]))[hits (xs.take i.val) f (f xs[i])]? =
      some xs[i] := by
  let p := fun x => f x == f xs[i]
  have h : xs.filter p = (xs.take i.val).filter p ++ xs[i] :: (xs.drop (i.val+1)).filter p := by
    calc
      _ = (xs.take i.val ++ xs.drop i.val).filter p := by rw [List.take_append_drop]
      _ = _ := by
        rw [List.filter_append,List.drop_eq_getElem_cons i.isLt,List.filter_cons_of_pos]
        all_goals simp [p]
  change (xs.filter p)[((xs.take i.val).filter p).length]? = _
  rw [h,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem bins_get (i : Fin xs.length) (hi : f xs[i] < K) :
    (bins xs f K)[pos xs f i]? = some xs[i] := by
  induction K,hi using Nat.le_induction with
  | base =>
    rw [bins_succ,pos,← bins_length,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact filter_at_pos xs f i
  | succ K _ ih =>
    rw [bins_succ,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).choose]
    exact ih

/-- Offsets within a fixed bucket increase strictly with the input index. -/
theorem pos_lt_of_key_eq {i j : Fin xs.length} (h : i < j) (eq : f xs[i] = f xs[j]) :
    pos xs f i < pos xs f j := by
  have sub : (xs.take (i.val+1)).Sublist (xs.take j.val) := List.take_sublist_take_left h
  have le := (sub.filter (fun x => f x == f xs[i])).length_le
  rw [List.take_succ_eq_append_getElem i.isLt,List.filter_append,List.length_append,
    List.filter_cons_of_pos (by simp),List.filter_nil,List.length_cons,List.length_nil] at le
  rw [pos,pos,← eq]
  exact Nat.add_lt_add_left le _

/-- A stable scatter is a permutation with one distinct output address per
input occurrence. The offset is the number of lower keys plus the number
of earlier occurrences of the same key. -/
theorem bins_spec (hf : ∀ x ∈ xs, f x < K) :
    let ys := bins xs f K
    (∑ j ∈ range K, hits xs f j) = xs.length ∧ ys.Perm xs ∧
    Function.Injective (pos xs f) ∧
    ∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i] := by
  have perm := bins_perm_filter xs f K
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hf x hx))] at perm
  have get (i : Fin xs.length) := bins_get xs f K i (hf _ (List.getElem_mem i.isLt))
  refine ⟨(bins_length xs f K).symm.trans perm.length_eq,perm,?_,
    fun i => List.getElem?_eq_some_iff.mp (get i)⟩
  intro i j he
  have same : xs[i] = xs[j] := by
    have h := get i
    rw [he,get j] at h
    exact (Option.some.inj h).symm
  rcases lt_trichotomy i j with h|h|h
  · exact ((pos_lt_of_key_eq xs f h (congrArg f same)).ne he).elim
  · exact h
  · exact ((pos_lt_of_key_eq xs f h (congrArg f same.symm)).ne he.symm).elim

end XYSort.RAM.Count
end

-- Solutions.RadixOrder
section
namespace XYSort.RAM.Count
/-- A stable bucket pass gives the new digit priority, preserving the
previous order relation between entries with equal digits. -/
theorem bins_lex (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ) {R : ℕ → ℕ → Prop}
    (h : xs.Pairwise R) :
    (bins xs f K).Pairwise (fun x y => f x < f y ∨ f x = f y ∧ R x y) := by
  induction K with
  | zero => simp [bins]
  | succ K ih =>
    rw [bins_succ,List.pairwise_append]
    refine ⟨ih,List.pairwise_filter.mpr ?_,?_⟩
    · apply h.imp
      intro x y hxy hx hy
      exact .inr ⟨(beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm,hxy⟩
    · intro x hx y hy
      have hx' := (bins_perm_filter xs f K).mem_iff.mp hx
      have hl : f x < K := of_decide_eq_true (List.mem_filter.mp hx').2
      have he : f y = K := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact .inl (he.symm ▸ hl)

variable (xs : List ℕ) (k : ℕ → ℕ) (K : ℕ)
/-- Stable radix passes, from the least significant digit upwards. -/
def sweeps : ℕ → List ℕ
  | 0 => xs
  | t+1 => bins (sweeps t) (digit k (K^t) K) K

theorem sweeps_perm (t : ℕ) (hK : 0 < K) : (sweeps xs k K t).Perm xs := by
  induction t with
  | zero => exact List.Perm.refl xs
  | succ t ih =>
    rw [sweeps]
    exact (bins_spec _ (digit k (K^t) K) K (fun _ _ => Nat.mod_lt _ hK)).2.1.trans ih

/-- After t passes only the low t digits participate in the order. -/
theorem sweeps_mod (t : ℕ) (hK : 0 < K) :
    (sweeps xs k K t).Pairwise (fun x y => k x % K^t ≤ k y % K^t) := by
  induction t with
  | zero => exact List.pairwise_of_forall (by simp [Nat.mod_one])
  | succ t ih =>
    rw [sweeps,pow_succ]
    apply (bins_lex _ (digit k (K^t) K) K ih).imp
    intro x y h
    rw [Nat.mod_mul, Nat.mod_mul (x := k y)]
    rcases h with h|⟨eq,le⟩
    · have ha := Nat.mul_le_mul_left (K^t) (show digit k (K^t) K x + 1 ≤ digit k (K^t) K y from h)
      rw [Nat.mul_add,Nat.mul_one] at ha
      unfold digit at ha
      have hb := Nat.mod_lt (k x) (pow_pos hK t)
      rw [Nat.add_comm (k x % K^t)]
      exact (Nat.add_le_add_left hb.le _).trans (ha.trans (Nat.le_add_left _ _))
    · unfold digit at eq
      rw [eq]
      exact Nat.add_le_add_right le _

theorem sweeps_sorted (t : ℕ) (hK : 0 < K) (fit : ∀ x ∈ xs, k x < K^t) :
    (sweeps xs k K t).Pairwise (fun x y => k x ≤ k y) := by
  have perm := sweeps_perm xs k K t hK
  apply (sweeps_mod xs k K t hK).imp_of_mem
  intro x y hx hy h
  rwa [Nat.mod_eq_of_lt (fit _ (perm.mem_iff.mp hx)),
    Nat.mod_eq_of_lt (fit _ (perm.mem_iff.mp hy))] at h

end XYSort.RAM.Count
end

-- Solutions.CountPrefix
section
namespace XYSort.RAM.Count
open Finset MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem setup_ok {D K src : ℕ}
    (hs : src = 9 ∨ src = 28) (h1 : s.reg 1 = 1) (h9 : s.reg 9 = 0)
    (hD : s.reg 23 = D) (hK : s.reg 25 = K) (hp : 0 < K)
    (fit : D+K < radix P n) (start : s.reg src < radix P n) :
    ∃ z, Exec P X Y tape (straight (scanSetup src)) s 4 z ∧
      z.mem = s.mem ∧ Stable s z 21 ∧ z.reg 2 = D ∧ z.reg 3 = D+K-1 ∧
      z.reg 4 = s.reg src := by
  have fd : D < radix P n := by omega
  have dec : (D+K+radix P n-1) % radix P n = D+K-1 := by
    rw [show D+K+radix P n-1 = radix P n+(D+K-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y (scanSetup src) tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [scanSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 4 by omega,if_false]
  · simp (config := {decide := true}) only [scanSetup,calculate,Prim.eval,Data.write,Op.eval,
      show src ≠ 2 by omega,show src ≠ 3 by omega,if_false,if_true,h1,h9,hD,hK,
      add_zero,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt fit,dec,Nat.mod_eq_of_lt start,and_self]

private theorem scan_ok {D K src cost : ℕ} {body : Cmd} (f : ℕ → ℕ)
    (hs : src = 9 ∨ src = 28) (base : Base n s)
    (hD : s.reg 23 = D) (hK : s.reg 25 = K) (hp : 0 < K)
    (fit : D+K < radix P n) (start : s.reg src < radix P n) (hinit : s.reg src = f 0)
    (step : ∀ i < K, ∀ (b : Data) (w : ℕ → Fin (radix P n)),
      b.reg 2 = D+i → b.reg 4 = f i → b.mem (D+i) = s.mem (D+i) →
      ∃ z, Exec P X Y w body b cost z ∧ Stable b z 21 ∧
        z.reg 2 = b.reg 2 ∧ z.reg 3 = b.reg 3 ∧ z.reg 4 = f (i+1) ∧
        ∀ j, z.mem j = if j = D+i then f i else b.mem j) :
    ∃ z, Exec P X Y tape (scanCmd src body) s (4+((cost+3)*K+2)) z ∧
      Stable s z 21 ∧ Frame s z D K ∧ Table z D K f := by
  obtain ⟨a,setup,am,stable,a2,a3,a4⟩ :=
    setup_ok P X Y tape s hs base.2.1 base.2.2 hD hK hp fit start
  let I (i : ℕ) (b : Data) :=
    Stable s b 21 ∧ b.reg 4 = f i ∧ Frame s b D i ∧ Table b D i f
  have init : I 0 a := ⟨stable,a4.trans hinit,fun _ _ => congrFun am _,fun _ h => by omega⟩
  have next (i : ℕ) (hi : i < K) (b : Data) (w : ℕ → Fin (radix P n))
      (b2 : b.reg 2 = D+i) (b3 : b.reg 3 = D+K-1) (b1 : b.reg 1 = 1) (inv : I i b) :
      ∃ z, Exec P X Y w body b cost z ∧
        z.reg 2 = D+i ∧ z.reg 3 = D+K-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (D+i+1)) := by
    obtain ⟨bst,b4,bfr,bt⟩ := inv
    obtain ⟨z,run,zst,z2,z3,z4,zm⟩ := step i hi b w b2 b4 (bfr _ (Or.inr le_rfl))
    refine ⟨z,run,z2.trans b2,z3.trans b3,(zst 1 (by decide)).trans b1,?_,z4,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j ≠ 2 by omega)]
      exact (zst j hj).trans (bst j hj)
    · intro j hj
      change z.mem j = s.mem j
      rw [zm,if_neg (by omega),bfr _ (by omega)]
    · intro j hj
      change z.mem (D+j) = f j
      rw [zm]
      by_cases he : j = i
      · subst j; rw [if_pos rfl]
      · rw [if_neg (by omega),bt j (by omega)]
  obtain ⟨z,run,_,_,_,sz,_,fr,tab⟩ :=
    exec_range P X Y (dropTape tape 4) a body I cost (cur := 2) (last := 3)
      (one := 1) (base := D) (m := K) (by decide) (by decide) (by omega) fit
      a2 a3 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq setup run,sz,fr,tab⟩

theorem clear_correct : ClearSpec clearCmd := by
  intro n P X Y tape s d K fit hp base hd hk
  have start : s.reg 9 < radix P n := by rw [base.2.2]; exact radix_pos P n
  obtain ⟨z,run,ok⟩ := scan_ok P X Y tape s (src := 9) (cost := 1) (body := .store 2 4)
    (fun _ => 0) (by decide) base hd hk hp fit start base.2.2 (by
      intro i _ b w b2 b4 _
      refine ⟨_,.prim (.store 2 4),fun _ _ => rfl,rfl,rfl,b4,?_⟩
      intro j
      simp only [Prim.eval,Data.store,b2,b4])
  exact ⟨_,by omega,z,run,ok⟩

theorem prefix_correct : PrefixSpec prefixCmd := by
  intro n P X Y tape s d K b m c fit space hp base hd hk hb tab total
  let f (i : ℕ) := b + ∑ j ∈ range i, c j
  have start : s.reg 28 < radix P n := by omega
  have step (i : ℕ) (hi : i < K) (r : Data) (w : ℕ → Fin (radix P n))
      (r2 : r.reg 2 = d+i) (r4 : r.reg 4 = f i) (before : r.mem (d+i) = s.mem (d+i)) :
      ∃ z, Exec P X Y w (straight prefixBody) r 3 z ∧ Stable r z 21 ∧
        z.reg 2 = r.reg 2 ∧ z.reg 3 = r.reg 3 ∧ z.reg 4 = f (i+1) ∧
        ∀ j, z.mem j = if j = d+i then f i else r.mem j := by
    have eq : f (i+1) = f i + c i := by simp only [f,sum_range_succ,Nat.add_assoc]
    have bound : f (i+1) ≤ b+m := by
      unfold f
      rw [← total]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (range_mono hi)) _
    have cf : c i < radix P n := by omega
    have sf : f i + c i < radix P n := by omega
    refine ⟨_,straight_exec P X Y prefixBody w r,?_,rfl,rfl,?_,?_⟩
    · intro j hj
      simp only [prefixBody,calculate,Prim.eval,Data.write,Data.store,show j ≠ 4 by omega,
        show j ≠ 5 by omega,if_false]
    · simp (config := {decide := true}) only [prefixBody,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,r2,r4,before,tab i hi,Nat.mod_eq_of_lt cf,
        Nat.mod_eq_of_lt sf,eq]
    · intro j
      simp (config := {decide := true}) only [prefixBody,calculate,Prim.eval,Data.write,
        Data.store,if_false,r2,r4]
  obtain ⟨z,run,ok⟩ := scan_ok P X Y tape s f (by decide) base hd hk hp fit start
    (by simp [f,hb]) step
  exact ⟨_,by omega,z,run,ok⟩

end XYSort.RAM.Count
end

-- Solutions.CountArray
section
namespace XYSort.RAM.Count
set_option maxHeartbeats 500000 in
private theorem bump {n a d m K e w b i x : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (k : ℕ → ℕ)
    (regs : Regs s a d m K e w b) (one : s.reg 1 = 1) (idx : s.reg 2 = i)
    (key : s.mem (e+x) = k x) (id : s.mem (a+i) = x)
    (ha : a+i < radix P n) (hd : d+K < radix P n) (pos : 0 < K)
    (he : e+x < radix P n) (hk : k x < radix P n)
    (fit : s.mem (d+digit k w K x)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight countBody) s 10 z ∧ z.reg 2 = i ∧
      MS.Stable s z 21 ∧ ∀ j, z.mem j =
        if j = d+digit k w K x then s.mem (d+digit k w K x)+1 else s.mem j := by
  obtain ⟨ra,rd,_,rK,re,rw',_⟩ := regs
  have hx : x < radix P n := by omega
  have hdiv : k x / w < radix P n := (Nat.div_le_self _ _).trans_lt hk
  have lb : digit k w K x < K := Nat.mod_lt _ pos
  have hb : digit k w K x < radix P n := by omega
  have hb' : d+digit k w K x < radix P n := by omega
  have hc : s.mem (d+digit k w K x) < radix P n := by omega
  refine ⟨_,straight_exec P X Y countBody tape s,?_,?_,?_⟩
  · exact idx
  · intro j hj
    simp only [countBody,calculate,Prim.eval,Data.store,Data.write,
      show j ≠ 3 by omega,show j ≠ 4 by omega,if_false]
  · intro j
    unfold digit at hb hb' hc fit ⊢
    simp (config := {decide := true}) only [countBody,calculate,Prim.eval,Data.store,Data.write,
      Op.eval,if_false,if_true,ra,rd,rK,re,rw',idx,one,key,id,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hdiv,
      Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb',Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit]

/-- After visiting the suffix beginning at i, each counter equals the
number of hits in that suffix. No register above 21 is changed. -/
theorem count_correct : CountSpec countCmd := by
  intro n P X Y tape s a d K e w b k xs ha hd pos _ _ sep bounds base regs ids keys zeros
  let f := digit k w K
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < d ∨ d+K ≤ j → mem j = s.mem j) ∧
    (∀ r < K, mem (d+r) = hits (xs.drop i) f r)
  have init : I xs.length s.mem := by
    refine ⟨fun _ _ => rfl,fun r hr => ?_⟩
    simpa [hits] using zeros r hr
  have step (i : ℕ) (hi : i < xs.length) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : MS.Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight countBody) v 10 z ∧ z.reg 2 = i ∧
        MS.Stable v z 21 ∧ I i z.mem := by
    have hv : Regs v a d xs.length K e w b := by
      unfold Regs
      rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
        keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
      exact regs
    have mem : xs[i] ∈ xs := List.getElem_mem hi
    obtain ⟨he,hk,out⟩ := bounds xs[i] mem
    have key := (inv.1 (e+xs[i]) out).trans (keys xs[i] mem)
    have id := (inv.1 (a+i) (by unfold MS.Apart at sep; omega)).trans (ids i hi)
    have digit_lt : f xs[i] < K := Nat.mod_lt _ pos
    have fit : v.mem (d+f xs[i])+1 < radix P n := by
      rw [inv.2 _ digit_lt]
      have len : hits (xs.drop (i+1)) f (f xs[i]) ≤ (xs.drop (i+1)).length :=
        List.length_filter_le _ _
      rw [List.length_drop] at len
      omega
    obtain ⟨z,run,zi,zk,write⟩ := bump P X Y u v k hv
      ((keep 1 (by decide)).trans base.2.1) vi key id (by omega) hd pos he hk fit
    change ∀ j, z.mem j = if j = d+f xs[i] then v.mem (d+f xs[i])+1 else v.mem j at write
    refine ⟨z,run,zi,zk,?_,?_⟩
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro r hr
      rw [write,List.drop_eq_getElem_cons hi]
      by_cases eq : f xs[i] = r
      · rw [eq,if_pos rfl,inv.2 r hr]
        simp only [hits,List.filter_cons,beq_iff_eq,eq,if_true,List.length_cons]
      · rw [if_neg (by omega),inv.2 r hr]
        simp only [hits,List.filter_cons,beq_iff_eq,eq,if_false]
  obtain ⟨z,run,keep,frame,table⟩ := exec_descend P X Y tape s 24 xs.length
    (straight countBody) 10 I base.2.1 base.2.2 regs.2.2.1 (by omega) init step
  refine ⟨(10+3)*xs.length+3,by omega,z,run,keep,frame,?_⟩
  simpa only [List.drop_zero,Table] using table

end XYSort.RAM.Count
end

-- Solutions.Scatter
section
namespace XYSort.RAM.Count
open Finset MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem scatter_setup {a m : ℕ} (hp : 0 < m) (fit : a+m < radix P n)
    (h1 : s.reg 1 = 1) (h9 : s.reg 9 = 0) (h22 : s.reg 22 = a) (h24 : s.reg 24 = m) :
    ∃ z, Exec P X Y tape (straight scatterSetup) s 3 z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ z.reg 2 = a ∧ z.reg 3 = a+m-1 := by
  have fa : a < radix P n := by omega
  have dec : (a+m+radix P n-1) % radix P n = a+m-1 := by
    rw [show a+m+radix P n-1 = radix P n+(a+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y scatterSetup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [scatterSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,if_false]
  · simp (config := {decide := true}) only [scatterSetup,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h1,h9,h22,h24,add_zero,Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt fit,dec,and_self]

private theorem scatter_step {d K e w x out : ℕ} {k : ℕ → ℕ}
    (h1 : s.reg 1 = 1) (h23 : s.reg 23 = d) (h25 : s.reg 25 = K)
    (h26 : s.reg 26 = e) (h27 : s.reg 27 = w)
    (read : s.mem (s.reg 2) = x) (key : s.mem (e+x) = k x)
    (ptr : s.mem (d+digit k w K x) = out)
    (fit : d+K < radix P n) (hk : 0 < K) (fx : e+x < radix P n)
    (fk : k x < radix P n) (fo : out+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight scatterBody) s 10 z ∧
      (∀ j, j < 4 ∨ 6 < j → z.reg j = s.reg j) ∧
      ∀ p, z.mem p = if p = d+digit k w K x then out+1 else
        if p = out then x else s.mem p := by
  have xx : x < radix P n := by omega
  have div := (Nat.div_le_self (k x) w).trans_lt fk
  have idx : digit k w K x < K := Nat.mod_lt _ hk
  have fd : d+digit k w K x < radix P n := by omega
  have fi : digit k w K x < radix P n := by omega
  have outFit : out < radix P n := by omega
  refine ⟨_,straight_exec P X Y scatterBody tape s,?_,?_⟩
  · intro j hj
    simp only [scatterBody,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
  · intro p
    unfold digit at fd fi ptr ⊢
    simp (config := {decide := true}) only [scatterBody,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,h1,h23,h25,h26,h27,read,key,ptr,
      Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt fx,Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt div,
      Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt outFit,Nat.mod_eq_of_lt fo]

private theorem scatter_hits (xs : List ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < xs.length) (j : ℕ) :
    hits (xs.take (i+1)) f j = hits (xs.take i) f j + if f xs[i] = j then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [hits,List.filter_append,List.length_append]
  by_cases h : f xs[i] = j <;> simp [h]

private theorem scatter_done (z : Data) (b : ℕ) (f : ℕ → ℕ) (xs ys : List ℕ)
    (len : ys.length = xs.length) (inj : Function.Injective (pos xs f))
    (spec : ∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i])
    (done : ∀ i : Fin xs.length, i.val < xs.length → z.mem (b+pos xs f i) = xs[i]) :
    At z b ys := by
  have valid (i : Fin xs.length) : pos xs f i < xs.length := by
    rw [← len]
    exact (spec i).choose
  let dst : Fin xs.length → Fin xs.length := fun i => ⟨pos xs f i,valid i⟩
  have inj' : Function.Injective dst := fun _ _ e => inj (congrArg Fin.val e)
  intro j hj
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj' ⟨j,by omega⟩
  have he : pos xs f i = j := congrArg Fin.val hi
  subst j
  exact (done i i.isLt).trans (spec i).choose_spec.symm

private def ScatterFrame (s z : Data) (d K b m : ℕ) :=
  ∀ p, (p < d ∨ d+K ≤ p) → (p < b ∨ b+m ≤ p) → z.mem p = s.mem p

private def ScatterInv (s : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) (u : Data) :=
  Stable s u 21 ∧ ScatterFrame s u d K b xs.length ∧
  Table u d K (fun j => b + (∑ t ∈ range j, hits xs f t) + hits (xs.take i) f j) ∧
  ∀ j : Fin xs.length, j.val < i → u.mem (b+pos xs f j) = xs[j]

private theorem scatter_update (u z : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (i : ℕ) (hi : i < xs.length) (sep : Apart d K b xs.length)
    (lt : f xs[i] < K) (valid : ∀ j, pos xs f j < xs.length)
    (inj : Function.Injective (pos xs f)) (inv : ScatterInv s d K b xs f i u)
    (reg : ∀ j, j < 4 ∨ 6 < j → z.reg j = u.reg j)
    (mem : ∀ p, z.mem p = if p = d+f xs[i] then b+pos xs f ⟨i,hi⟩+1 else
        if p = b+pos xs f ⟨i,hi⟩ then xs[i] else u.mem p) (B a : ℕ) :
    ScatterInv s d K b xs f (i+1) (z.write B 2 (a+i+1)) := by
  obtain ⟨keep,frame,tab,done⟩ := inv
  unfold Apart at sep
  have good := valid ⟨i,hi⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact (show (z.write B 2 (a+i+1)).reg j = z.reg j from if_neg (by omega)).trans
      ((reg j (by omega)).trans (keep j hj))
  · intro p hp hq
    change z.mem p = s.mem p
    rw [mem,if_neg (by omega),if_neg (by omega),frame p hp hq]
  · intro j hj
    change z.mem (d+j) = _
    dsimp only
    rw [mem,scatter_hits xs f hi j]
    by_cases h : f xs[i] = j
    · subst j
      rw [if_pos rfl,if_pos rfl]
      simp only [pos,Nat.add_assoc]
      rfl
    · rw [if_neg (by omega),if_neg (by omega),tab j hj,if_neg h,add_zero]
  · intro j hj
    change z.mem (b+pos xs f j) = xs[j]
    have vj := valid j
    rw [mem,if_neg (by omega)]
    by_cases h : j = ⟨i,hi⟩
    · subst j
      rw [if_pos rfl]
      rfl
    · have ne := inj.ne h
      have ne' : j.val ≠ i := fun e => h (Fin.ext e)
      rw [if_neg (by omega),done j (by omega)]

theorem scatter_correct : ScatterSpec scatterCmd := by
  intro n P X Y tape s a d K e w b k xs ys ha hd hb hk _ _ sepD sepB sep keyFit
    base regs src keys f table len inj spec
  obtain ⟨_,h1,h9⟩ := base
  obtain ⟨h22,h23,h24,h25,h26,h27,_⟩ := regs
  by_cases empty : xs.length = 0
  · refine ⟨1,by omega,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro i hi
    omega
  have valid (j : Fin xs.length) : pos xs f j < xs.length :=
    (spec j).choose.trans_eq len
  obtain ⟨r,setup,rm,rs,r2,r3⟩ := scatter_setup P X Y (dropTape tape 1) s
    (by omega) ha h1 h9 h22 h24
  let I := ScatterInv s d K b xs f
  have init : I 0 r := by
    refine ⟨rs,fun p _ _ => congrFun rm p,?_,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj
    rw [rm,table j hj]
    simp [hits]
  have step (i : ℕ) (hi : i < xs.length) (u : Data) (t : ℕ → Fin (radix P n))
      (u2 : u.reg 2 = a+i) (u3 : u.reg 3 = a+xs.length-1)
      (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ z, Exec P X Y t (straight scatterBody) u 10 z ∧
        z.reg 2 = a+i ∧ z.reg 3 = a+xs.length-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (a+i+1)) := by
    have stable := inv.1
    have frame := inv.2.1
    have tab := inv.2.2.1
    have lt : f xs[i] < K := Nat.mod_lt _ hk
    obtain ⟨fx,fk,kD,kB⟩ := keyFit xs[i] (List.getElem_mem hi)
    have read : u.mem (u.reg 2) = xs[i] := by
      unfold Apart at sepD sepB
      rw [u2,frame _ (by omega) (by omega),src i hi]
    have key : u.mem (e+xs[i]) = k xs[i] :=
      (frame _ kD kB).trans (keys _ (List.getElem_mem hi))
    have ptr : u.mem (d+f xs[i]) = b+pos xs f ⟨i,hi⟩ := by
      rw [tab _ lt]
      dsimp only [pos]
      rw [Nat.add_assoc]
      rfl
    have fo : b+pos xs f ⟨i,hi⟩+1 < radix P n := by
      have := valid ⟨i,hi⟩
      omega
    obtain ⟨z,hz,keep,mem⟩ := scatter_step P X Y t u u1
      ((stable 23 (by decide)).trans h23) ((stable 25 (by decide)).trans h25)
      ((stable 26 (by decide)).trans h26) ((stable 27 (by decide)).trans h27)
      read key ptr hd hk fx fk fo
    exact ⟨z,hz,(keep _ (by decide)).trans u2,(keep _ (by decide)).trans u3,
      (keep _ (by decide)).trans u1,
      scatter_update s u z d K b xs f i hi sep lt valid inj inv keep mem _ _⟩
  obtain ⟨z,loop,_,_,_,stable,frame,_,done⟩ :=
    exec_range P X Y (dropTape (dropTape tape 1) 3) r (straight scatterBody) I 10
      (cur := 2) (last := 3) (one := 1) (base := a) (m := xs.length)
      (by decide) (by decide) (by omega) ha r2 r3 ((rs 1 (by decide)).trans h1) init step
  exact ⟨1+(3+((10+3)*xs.length+2))+1,by omega,z,.ifFalse (by omega) (.seq setup loop),
    stable,frame,scatter_done z b f xs ys len inj spec done⟩

end XYSort.RAM.Count
end

-- Solutions.CountPass
section
namespace XYSort.RAM.Count
open MS
private theorem retained {s z : Data} {n a d K e w b : ℕ} {k : ℕ → ℕ} {xs : List ℕ}
    (sep : Apart a xs.length d K)
    (safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x)
    (base : Base n s) (regs : Regs s a d xs.length K e w b)
    (ids : At s a xs) (keys : Keys s e k xs) (keep : Stable s z 21) (fr : Frame s z d K) :
    Base n z ∧ Regs z a d xs.length K e w b ∧ At z a xs ∧ Keys z e k xs := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨(keep 0 (by decide)).trans base.1, (keep 1 (by decide)).trans base.2.1,
      (keep 9 (by decide)).trans base.2.2⟩
  · unfold Regs
    rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
      keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
    exact regs
  · intro i hi
    exact (fr _ (by unfold Apart at sep; omega)).trans (ids i hi)
  · exact fun x hx => (fr _ (safe x hx)).trans (keys x hx)

/-- One stable counting-sort pass. The first three stages write only to
    the directory, leaving all input IDs and key words available for scatter. -/
theorem digit_correct {scatter : Cmd} (h : ScatterSpec scatter) :
    DigitSpec (digitCmd scatter) := by
  intro n P X Y tape s a d K e w b k xs ha hd hb hp hw hw' ad ab db space base regs ids keys
  let f := digit k w K
  obtain ⟨total,perm,inj,locations⟩ := bins_spec xs f K (fun _ _ => Nat.mod_lt _ hp)
  have safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x := fun x hx => (space x hx).2.2.1
  obtain ⟨i,ic,u,clear,us,uf,zero⟩ :=
    clear_correct P X Y tape s d K hd hp base regs.2.1 regs.2.2.2.1
  obtain ⟨ub,ur,ui,uk⟩ := retained ad safe base regs ids keys us uf
  obtain ⟨j,jc,v,count,vs,vf,counts⟩ :=
    count_correct P X Y (dropTape tape i) u a d K e w b k xs ha hd hp hw hw' ad
      (fun x hx => ⟨(space x hx).1,(space x hx).2.1,safe x hx⟩) ub ur ui uk zero
  obtain ⟨vb,vr,vi,vk⟩ := retained ad safe ub ur ui uk vs vf
  let tape' := dropTape (dropTape tape i) j
  obtain ⟨l,lc,r,prefixRun,rs,rf,ptrs⟩ :=
    prefix_correct P X Y tape' v d K b xs.length (hits xs f) hd hb hp vb
      vr.2.1 vr.2.2.2.1 vr.2.2.2.2.2.2 counts total
  obtain ⟨rb,rr,ri,rk⟩ := retained ad safe vb vr vi vk rs rf
  obtain ⟨m,mc,z,run,zs,zf,out⟩ :=
    h P X Y (dropTape tape' l) r a d K e w b k xs (bins xs f K) ha hd hb hp hw hw' ad ab db
      space rb rr ri rk ptrs perm.length_eq inj locations
  refine ⟨i+(j+(l+m)),by omega,z,.seq clear (.seq count (.seq prefixRun run)),?_,?_,out⟩
  · intro x hx
    rw [zs x hx,rs x hx,vs x hx,us x hx]
  · intro x hx hy
    rw [zf x hx hy,rf x hx,vf x hx,uf x hx]

theorem digit_pass_correct : DigitSpec (digitCmd scatterCmd) := digit_correct scatter_correct

end XYSort.RAM.Count
end

-- Solutions.TwoArrays
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem two_array_bound (hP : 15 ≤ P.factor) (n : ℕ) :
    1+n^2+n^2 < radix P n := by
  have h : (n+1)^3 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (n^3)]) (h.trans_lt (radix_lower P n))

/-- The loop preserves the inclusive upper bound and the step register,
leaving its cursor just beyond the first array. -/
theorem exec_keyArray_cursor (hP : 15 ≤ P.factor) (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape keyArray (initial n) (keyTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+n^2 ∧ z.reg 2 = n^2 ∧ z.reg 3 = 1 ∧
      ∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val := by
  let B := radix P n
  have bound : 1+n^2 < B := lt_of_le_of_lt (Nat.le_add_right _ _) (two_array_bound P hP n)
  have one : 1 < B := by omega
  have sq : n*n < B := by rw [← pow_two]; omega
  let s := (((initial n).write B 1 1).write B 2 (n*n)).write B 3 1
  have init : Exec P X Y tape
      (.seq (.const 1 1) (.seq (.bin 2 .mul 0 0) (.const 3 1))) (initial n) 3 s :=
    .seq (.prim (.const 1 1)) (.seq (.prim (.bin 2 .mul 0 0)) (.prim (.const 3 1)))
  have h1 : s.reg 1 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  have h2 : s.reg 2 = n^2 := by simp [s,Data.write,Nat.mod_eq_of_lt sq,pow_two]
  have h3 : s.reg 3 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  obtain ⟨z,words,hz,regs,mem,_⟩ :=
    exec_fillWords P X Y (dropTape tape 3) s (by decide) h1 (by omega) h3 bound
  refine ⟨z,?_,(regs 0 (by decide) (by decide)).trans rfl,hz,
    (regs 2 (by decide) (by decide)).trans h2,(regs 3 (by decide) (by decide)).trans h3,?_⟩
  · rw [show keyTime n = 3+(5*n^2+2) by unfold keyTime; omega]
    exact .seq init words
  intro i hi
  rw [mem i hi,dropTape,show 3+(5*i+1) = 5*i+4 by omega]

/-- After the second loop, the original key array is intact. -/
theorem exec_twoArrays (hP : 15 ≤ P.factor) (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape twoArrays (initial n) (arrayTime n) z ∧ z.reg 0 = n ∧
      (∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val) ∧
      (∀ i < n^2, z.mem (1+n^2+i) = (tape (keyTime n+(5*i+2))).val) := by
  obtain ⟨s,first,h0,h1,h2,h3,keys⟩ := exec_keyArray_cursor P X Y hP tape
  let B := radix P n
  let r := s.write B 2 (s.reg 2 + s.reg 2)
  let tail := dropTape tape (keyTime n)
  have double : Exec P X Y tail (.bin 2 .add 2 2) s 1 r := .prim _
  have bound : 1+n^2+n^2 < B := two_array_bound P hP n
  have r1 : r.reg 1 = 1+n^2 := h1
  have r2 : r.reg 2 = 1+n^2+n^2-1 := by
    have fit : n^2+n^2 < B := by omega
    simp only [r,Data.write,if_true,h2,Nat.mod_eq_of_lt fit]
    omega
  have r3 : r.reg 3 = 1 := h3
  obtain ⟨z,second,_,reg,mem,old⟩ :=
    exec_fillWords P X Y (dropTape tail 1) r (by omega) r1 r2 r3 bound
  refine ⟨z,.seq first (.seq double second),(reg 0 (by decide) (by decide)).trans h0,?_,?_⟩
  · intro i hi
    rw [old _ (Or.inl (by omega))]
    exact keys i hi
  · intro i hi
    rw [mem i hi]
    unfold tail dropTape
    rw [show 1+(5*i+1) = 5*i+2 by omega]

end XYSort.RAM
end

-- Solutions.DecodeLoop
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem decode_space (hP : 15 ≤ P.factor) (hn : 4 ≤ n) :
    1+3*n^2 < radix P n ∧ (scales n+1)*2^scales n < radix P n ∧
    2^scales n+n^2+1 < radix P n := by
  have size := query_size hn
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
  have pow : 2^scales n ≤ n^5 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (scales n))).trans size
  have cap := radix_power_lt P n (a := 6) (by omega)
  have large : 4*n^5 ≤ n^6 := (Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' n 5).symm
  have lo : n^2 ≤ n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 0 < n^2 := Nat.pow_pos (by omega)
  omega

private theorem exec_decodeStep (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w : Fin (n^2) → Fin (radix P n)) (i : Fin (n^2))
    (h0 : s.reg 0 = n) (h1 : s.reg 1 = 1+2*n^2+i.val)
    (h3 : s.reg 3 = 1) (h5 : s.reg 5 = scales n) (h6 : s.reg 6 = i.val)
    (read : s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeStep s 17 z ∧
      z.reg 1 = 1+2*n^2+(i.val+1) ∧ z.reg 6 = i.val+1 ∧
      (∀ j < 6, j ≠ 1 → z.reg j = s.reg j) ∧
      ∀ j, z.mem j = if j = 1+2*n^2+i.val then destination i (decodeQueries (scales n) w i)
        else s.mem j := by
  obtain ⟨space,fit,large⟩ := decode_space P hP hn
  obtain ⟨r,exec,mem,regs,out⟩ := destination_exec P X Y tape s w i h0 h3 h5 h6
    read (by omega) fit (by omega)
  let z := ((r.store 1 8).write (radix P n) 1 (r.reg 1 + r.reg 3)).write
    (radix P n) 6 (r.reg 6 + r.reg 3)
  have a : r.reg 1 = 1+2*n^2+i.val := (regs _ (by decide)).trans h1
  have b : r.reg 3 = 1 := (regs _ (by decide)).trans h3
  have c : r.reg 6 = i.val := (regs _ (by decide)).trans h6
  refine ⟨z,.seq exec (.seq (.prim (.store 1 8))
    (.seq (.prim (.bin 1 .add 1 3)) (.prim (.bin 6 .add 6 3)))),?_,?_,?_,?_⟩
  · have h : 1+2*n^2+i.val+1 < radix P n := by omega
    simp [z,Data.write,a,b,Nat.mod_eq_of_lt h]; omega
  · have h : i.val+1 < radix P n := by omega
    simp [z,Data.write,c,b,Nat.mod_eq_of_lt h]
  · intro j hj ne
    simp [z,Data.write,Data.store,ne,show j ≠ 6 by omega,regs j (by omega)]
  · intro j
    simp [z,Data.write,Data.store,mem,a,out]

theorem exec_decodeLoop (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (w : Fin (n^2) → Fin (radix P n)) (tape : ℕ → Fin (radix P n)) (s : Data)
    {a m : ℕ} (len : a + m = n^2)
    (h0 : s.reg 0 = n) (h1 : s.reg 1 = 1+2*n^2+a) (h2 : s.reg 2 = 3*n^2)
    (h3 : s.reg 3 = 1) (h5 : s.reg 5 = scales n) (h6 : s.reg 6 = a)
    (read : ∀ i : Fin (n^2), s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeLoop s (19*m+2) z ∧
      z.reg 1 = 1+3*n^2 ∧ z.reg 6 = n^2 ∧ (∀ j < 6, j ≠ 1 → z.reg j = s.reg j) ∧
      (∀ i : Fin (n^2), a ≤ i.val →
        z.mem (1+2*n^2+i.val) = destination i (decodeQueries (scales n) w i)) ∧
      (∀ j, j < 1+2*n^2+a ∨ 1+3*n^2 ≤ j → z.mem j = s.mem j) := by
  induction m generalizing a tape s with
  | zero =>
    exact ⟨s,.whileFalse (by omega),by omega,by omega,fun _ _ _ => rfl,
      fun i h => by omega,fun _ _ => rfl⟩
  | succ m ih =>
    let i : Fin (n^2) := ⟨a,by omega⟩
    obtain ⟨r,step,r1,r6,regs,mem⟩ := exec_decodeStep P X Y hP hn
      (dropTape tape 1) s w i h0 h1 h3 h5 h6 (read i)
    have next (j : Fin (n^2)) : r.mem (1+n^2+j.val) = (w j).val := by
      rw [mem,if_neg (by omega),read]
    obtain ⟨z,loop,z1,z6,rest,inside,outside⟩ := ih (dropTape tape 19) r (a := a+1)
      (by omega) ((regs _ (by decide) (by decide)).trans h0) r1
      ((regs _ (by decide) (by decide)).trans h2) ((regs _ (by decide) (by decide)).trans h3)
      ((regs _ (by decide) (by decide)).trans h5) r6 next
    refine ⟨z,?_,z1,z6,fun j hj ne => (rest j hj ne).trans (regs j hj ne),?_,?_⟩
    · rw [show 19*(m+1)+2 = 1+17+1+(19*m+2) by omega]
      exact .whileTrue (by omega) step loop
    · intro j hj
      rcases hj.eq_or_lt with eq|lt
      · have e : i = j := Fin.ext eq
        subst j
        rw [outside _ (Or.inl (by dsimp [i]; omega)),mem,if_pos rfl]
      · exact inside _ lt
    · intro j hj
      rw [outside j (by omega),mem,if_neg (by dsimp [i]; omega)]

private theorem exec_decodeInit (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (straight decodeInit) s 6 z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+2*n^2 ∧ z.reg 2 = 3*n^2 ∧
      z.reg 3 = 1 ∧ z.reg 4 = s.reg 4 ∧ z.reg 5 = s.reg 5 ∧ z.reg 6 = 0 ∧ z.mem = s.mem := by
  have h := (decode_space P hP hn).1
  have a : n*n < radix P n := by rw [← pow_two]; omega
  have b : n*n+n*n < radix P n := by rw [← pow_two]; omega
  have c : n*n+n*n+n*n < radix P n := by rw [← pow_two]; omega
  have d : n*n+n*n+1 < radix P n := by rw [← pow_two]; omega
  have e : 1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y decodeInit tape s,?_⟩
  simp (config := {decide := true}) only [decodeInit,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.zero_mod,pow_two]
  simp; omega

/-- Decode the entire second array into the next n² words. The caller
may retain the sample length in r4. All other memory is unchanged. -/
theorem exec_decodeArray (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w : Fin (n^2) → Fin (radix P n))
    (h0 : s.reg 0 = n) (h5 : s.reg 5 = scales n)
    (read : ∀ i : Fin (n^2), s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeArray s (decodeTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+3*n^2 ∧ z.reg 4 = s.reg 4 ∧
      z.reg 5 = scales n ∧ z.reg 6 = n^2 ∧
      (∀ i : Fin (n^2), z.mem (1+2*n^2+i.val) = destination i (decodeQueries (scales n) w i)) ∧
      (∀ j, j < 1+2*n^2 ∨ 1+3*n^2 ≤ j → z.mem j = s.mem j) := by
  obtain ⟨r,init,r0,r1,r2,r3,r4,r5,r6,mem⟩ := exec_decodeInit P X Y hP hn tape s h0
  obtain ⟨z,loop,z1,z6,regs,inside,outside⟩ :=
    exec_decodeLoop P X Y hP hn w (dropTape tape 6) r (a := 0) (m := n^2)
      (zero_add _) r0 r1 r2 r3 (r5.trans h5) r6 (by rw [mem]; exact read)
  refine ⟨z,?_,(regs _ (by decide) (by decide)).trans r0,z1,
    (regs _ (by decide) (by decide)).trans r4,(regs _ (by decide) (by decide)).trans
    (r5.trans h5),z6,fun i => inside i (Nat.zero_le _),?_⟩
  · rw [show decodeTime n = 6 + (19*n^2+2) by unfold decodeTime; omega]
    exact .seq init loop
  · intro j hj
    rw [outside j hj,mem]

end XYSort.RAM
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem exec_logStep (tape : ℕ → Fin (radix P n)) (s : Data)
    {i : ℕ} (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(i+1)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight logStep) s 3 z ∧
      z.reg 2 = 2^(i+1)+1 ∧ z.reg 5 = i+1 ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  have h : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have a : i+1 < radix P n := by omega
  have b : 2^(i+1) < radix P n := by omega
  refine ⟨_,straight_exec P X Y logStep tape s,?_,?_,?_,rfl⟩
  · simp (config := {decide := true}) only [logStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h3,h5,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt a,
      Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt space]
  · simp [logStep,calculate,Prim.eval,Data.write,Op.eval,h3,h5,Nat.mod_eq_of_lt a]
  · intro j h2 h5'
    simp [logStep,calculate,Prim.eval,Data.write,h2,h5']

private theorem exec_logLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    {x i m : ℕ} (len : i+m = Nat.clog 2 x)
    (h1 : s.reg 1 = x) (h2 : s.reg 2 = 2^i+1) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logLoop s (5*m+2) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  induction m generalizing i s tape with
  | zero =>
    have hx := Nat.le_pow_clog (show 1 < 2 by decide) x
    rw [← len,Nat.add_zero] at hx
    exact ⟨s,.whileFalse (by omega),by omega,fun _ _ _ => rfl,rfl⟩
  | succ m ih =>
    have lt : i < Nat.clog 2 x := by omega
    have test : 2^i < x := (Nat.lt_clog_iff_pow_lt (by decide)).mp lt
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ Nat.clog 2 x from lt)
    obtain ⟨r,step,r2,r5,regs,mem⟩ := exec_logStep P X Y (dropTape tape 1) s h3 h5 (by omega)
    obtain ⟨z,loop,z5,rest,mem'⟩ := ih (dropTape tape 5) r (i := i+1) (by omega)
      ((regs _ (by decide) (by decide)).trans h1) r2
      ((regs _ (by decide) (by decide)).trans h3) r5
    refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem'.trans mem⟩
    rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
    exact .whileTrue (by omega) step loop

theorem exec_logSetup (tape : ℕ → Fin (radix P n)) (s : Data) {x : ℕ}
    (h1 : s.reg 1 = x) (h3 : s.reg 3 = 1)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logSetup s (logTime x) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  let code : List Prim := [.const 2 2,.const 5 0]
  let r := calculate P X Y tape s code
  have two : 2 < radix P n := by have := Nat.two_pow_pos (Nat.clog 2 x); omega
  have r2 : r.reg 2 = 2^0+1 := by simp [r,code,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt two]
  have r5 : r.reg 5 = 0 := by simp [r,code,calculate,Prim.eval,Data.write]
  have regs (j : ℕ) (a : j ≠ 2) (b : j ≠ 5) : r.reg j = s.reg j := by
    simp [r,code,calculate,Prim.eval,Data.write,a,b]
  obtain ⟨z,loop,z5,rest,mem⟩ := exec_logLoop P X Y (dropTape tape 2) r
    (zero_add (Nat.clog 2 x)) ((regs _ (by decide) (by decide)).trans h1) r2
    ((regs _ (by decide) (by decide)).trans h3) r5 space
  refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem⟩
  rw [show logTime x = 2+(5*Nat.clog 2 x+2) by unfold logTime; omega]
  exact .seq (straight_exec P X Y code tape s) loop

private theorem scale_bound (hP : 15 ≤ P.factor) (hn : 4 ≤ n) {x : ℕ} (hx : x ≤ n^2) :
    2^(Nat.clog 2 x)+1 < radix P n := by
  have cap := (decode_space P hP hn).1
  by_cases h : 1 < x
  · have pos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    have pre := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have grow : 2^(Nat.clog 2 x) = 2^(Nat.clog 2 x).pred*2 := by
      rw [← pow_succ]
      exact congrArg (fun t => 2^t) (Nat.succ_pred_eq_of_pos pos).symm
    omega
  · have zero : Nat.clog 2 x ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [Nat.eq_zero_of_le_zero zero,pow_zero]
    have : 0 < n^2 := Nat.pow_pos (by omega)
    omega

private theorem exec_sampleCode (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = ell n) :
    ∃ z, Exec P X Y tape (straight sampleCode) s 7 z ∧
      z.reg 0 = n ∧ z.reg 1 = sampleLength n ∧ z.reg 3 = 1 ∧
      z.reg 4 = sampleLength n ∧ z.mem = s.mem := by
  let e := ell n * ell n
  let f := e * e
  have hden : f*f = sampleDenom n := by unfold f e sampleDenom Lpar; ring
  have he : ell n ≤ n^2 := Nat.clog_le_of_le_pow
    ((show 2*n ≤ n^2 by nlinarith).trans Nat.lt_two_pow_self.le)
  have he2 : e ≤ n^4 := (Nat.mul_le_mul he he).trans_eq (by ring)
  have he4 : f ≤ n^8 := (Nat.mul_le_mul he2 he2).trans_eq (by ring)
  have he8 : f*f ≤ n^16 := (Nat.mul_le_mul he4 he4).trans_eq (by ring)
  have a := he2.trans_lt (radix_power_lt P n (by omega))
  have b := he4.trans_lt (radix_power_lt P n (by omega))
  have c := he8.trans_lt (radix_power_lt P n (by omega))
  have cap := (decode_space P hP hn).1
  have d : n*n < radix P n := by rw [← pow_two]; omega
  have g : n*n+1 < radix P n := by rw [← pow_two]; omega
  have q : (n*n+1)/(f*f) < radix P n := (Nat.div_le_self _ _).trans_lt g
  have size : sampleLength n = (n*n+1)/(f*f) := by rw [sampleLength,hden,pow_two]
  unfold f e at b c q size
  unfold e at a
  refine ⟨_,straight_exec P X Y sampleCode tape s,?_⟩
  simp (config := {decide := true}) only [sampleCode,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,h3,h5,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt q,size,mul_one,and_self]

/-- Starting from n alone, compute the actual sample length and the
number of scales. Both logarithms are loops in the fixed program. -/
theorem exec_scaleSetup (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape scaleSetup s (scaleTime n) z ∧
      z.reg 0 = n ∧ z.reg 4 = sampleLength n ∧ z.reg 5 = scales n ∧ z.mem = s.mem := by
  let r := calculate P X Y tape s scaleInit
  have cap := (decode_space P hP hn).1
  have small : 2*n ≤ n^2 := by nlinarith
  have one : 1 < radix P n := by omega
  have fit : n+n < radix P n := by omega
  have r1 : r.reg 1 = 2*n := by
    simp [r,scaleInit,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt fit,two_mul]
  have r3 : r.reg 3 = 1 := by
    simp [r,scaleInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt one]
  let tail := dropTape tape 2
  obtain ⟨v,log₁,v5,reg,mem⟩ := exec_logSetup P X Y tail r r1 r3 (scale_bound P hP hn small)
  let tail' := dropTape tail (logTime (2*n))
  obtain ⟨u,sample,u0,u1,u3,u4,um⟩ := exec_sampleCode P X Y hP hn tail' v
    ((reg _ (by decide) (by decide)).trans h0) ((reg _ (by decide) (by decide)).trans r3) v5
  obtain ⟨z,log₂,z5,rest,zm⟩ := exec_logSetup P X Y (dropTape tail' 7) u u1 u3
    (scale_bound P hP hn (sampleLength_le (by omega)))
  exact ⟨z,.seq (straight_exec P X Y scaleInit tape s) (.seq log₁ (.seq sample log₂)),
    (rest _ (by decide) (by decide)).trans u0, (rest _ (by decide) (by decide)).trans u4,
    z5,zm.trans (um.trans mem)⟩

end XYSort.RAM
end

-- Solutions.BucketBudget
section
namespace XYSort.Bucket
open Finset
variable {n d L D : ℕ} [NeZero d]
theorem fullCost_bound (hn : 2 ≤ n) {s : ℕ} (hs : s ≤ n^2) :
    fullCost s ≤ 4*Lpar n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  have h : Nat.clog 2 (s+1) ≤ ell n * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact (show s+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _)
  unfold fullCost Lpar
  nlinarith

theorem windowCost_bound (hn : 2 ≤ n) :
    windowCost (3*(Lpar n)^2) ≤ 17*(Nat.log 2 (Nat.log 2 n)+1) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : ell n ≤ 2^(k+3) := by
    have : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show k+3 = k+1+2 from rfl,pow_add]
    omega
  have hp : 0 < (ell n)^4 := pow_pos (by have := (parameter_bounds hn).1; omega) _
  have h : Nat.clog 2 (2*(3*(Lpar n)^2)+1) ≤ 3+(k+3)*4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul,Lpar,← pow_mul (ell n)]
    exact (show 2*(3*(ell n)^4)+1 ≤ 2^3*(ell n)^4 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 4))
  unfold windowCost
  change _ ≤ 17*(k+1)
  omega

end XYSort.Bucket
end

-- Solutions.RestartBound
section
namespace XYSort.RAM
open Finset
/-- A short run consumes only its prefix. Count failing prefixes by extending
    all of them to a common length covering both the prefix and the test
    window. Each extension must have a bad test window. -/
theorem paths_to_prefix {body : Cmd} {P : Program} {n T u v : ℕ}
    {X Y : Fin n → ℝ} (B : Finset (Words P n v))
    (fast : ∀ tape, tapeSlice P n u v tape ∉ B →
      ∃ t ≤ T, ∃ z, Exec P X Y tape body (initial n) t z) :
    ∃ A : Finset (Words P n T),
      (A.card:ℝ) / Fintype.card (Words P n T) ≤ (B.card:ℝ) / Fintype.card (Words P n v) ∧
      ∀ w ∉ A, ∃ t ≤ T, ∃ z, Exec P X Y (padWords P w) body (initial n) t z := by
  classical
  let quick (w : Words P n T) := ∃ t ≤ T, ∃ z, Exec P X Y (padWords P w) body (initial n) t z
  let A := univ.filter (fun w => ¬ quick w)
  let L := max T (u+v)
  have hT : T ≤ L := le_max_left _ _
  have hv : u+v ≤ L := le_max_right _ _
  let slot : Fin v → Fin L := fun i => ⟨u+i.val,by omega⟩
  have inj : Function.Injective slot := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine ⟨A,?_,fun w hw => by
    by_contra slow
    exact hw (mem_filter.mpr ⟨mem_univ _,slow⟩)⟩
  rw [← prefix_fraction (radix_pos P n) hT A, ← slots_fraction (radix_pos P n) slot inj B]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  have slow := (mem_filter.mp (mem_filter.mp hw).2).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hg
  have window : tapeSlice P n u v (padWords P w) = w ∘ slot := by
    funext i
    rw [tapeSlice,padWords,dif_pos (by omega)]
    rfl
  obtain ⟨t,ht,z,run⟩ := fast (padWords P w) (by rwa [window])
  apply slow
  refine ⟨t,ht,z,run.replay _ ?_⟩
  intro i hi
  rw [padWords,padWords,dif_pos (hi.trans_le (ht.trans hT)),dif_pos (hi.trans_le ht)]
  rfl

/-- The deterministic bound and a high-probability path suffice. The test
    window may extend beyond the fast running time. -/
theorem timedCells_of_paths {body : Cmd} {factor c d e N : ℕ}
    (hf : 15 ≤ factor) (hn : 2 ≤ N)
    (all : let P := (guardedOutput body).program factor
      ∀ (n : ℕ), 0 < n → ∀ X Y : Fin n → ℝ,
        (∀ tape, ∃ t ≤ d * (n^2 * (Nat.log 2 n + 1)), ∃ z,
          Exec P X Y tape body (initial n) t z ∧ Ready X Y z) ∧
        (N ≤ n → ∃ (u v : ℕ) (B : Finset (Words P n v)),
          (B.card:ℝ) / Fintype.card (Words P n v) * (n:ℝ)^5 ≤ (e:ℝ) ∧
          ∀ tape, tapeSlice P n u v tape ∉ B →
            ∃ t ≤ c*budget n, ∃ z, Exec P X Y tape body (initial n) t z)) :
    TimedCells body factor c d e N := by
  refine ⟨hf,hn,?_⟩
  dsimp only
  intro n hp X Y
  obtain ⟨slow,fast⟩ := all n hp X Y
  refine ⟨slow,?_⟩
  intro hN
  obtain ⟨u,v,B,hB,ok⟩ := fast hN
  obtain ⟨A,hA,run⟩ := paths_to_prefix B ok
  exact ⟨A,(mul_le_mul_of_nonneg_right hA (by positivity)).trans hB,run⟩

end XYSort.RAM
end

-- Solutions.DecodedArrays
section
namespace XYSort.RAM
theorem decodedTime_eq (n : ℕ) :
    decodedTime n = 29*n^2 + 5*ell n + 5*scales n + 33 := by
  unfold decodedTime arrayTime keyTime scaleTime logTime decodeTime ell scales
  omega

theorem decodedTime_le {n : ℕ} (hn : 4 ≤ n) : decodedTime n ≤ 42*n^2 := by
  have he : ell n ≤ n^2 := Nat.clog_le_of_le_pow
    ((show 2*n ≤ n^2 by nlinarith).trans Nat.lt_two_pow_self.le)
  have hs : scales n ≤ n^2 := Nat.clog_le_of_le_pow
    ((sampleLength_le (by omega : 2 ≤ n)).trans Nat.lt_two_pow_self.le)
  rw [decodedTime_eq]
  nlinarith

variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem exec_decodedArrays (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape decodedArrays (initial n) (decodedTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+3*n^2 ∧ z.reg 4 = sampleLength n ∧
      z.reg 5 = scales n ∧ z.reg 6 = n^2 ∧
      (∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val) ∧
      (∀ i < n^2, z.mem (1+n^2+i) = (tape (keyTime n+(5*i+2))).val) ∧
      (∀ i : Fin (n^2), z.mem (1+2*n^2+i.val) = destination i
        (decodeQueries (scales n) (fun j : Fin (n^2) => tape (keyTime n+(5*j.val+2))) i)) ∧
      ∃ r, Exec P X Y tape twoArrays (initial n) (arrayTime n) r ∧
        ∀ j, j < 1+2*n^2 ∨ 1+3*n^2 ≤ j → z.mem j = r.mem j := by
  obtain ⟨r,first,r0,key,query⟩ := exec_twoArrays P X Y hP tape
  let tail := dropTape tape (arrayTime n)
  obtain ⟨s,setup,s0,s4,s5,mem⟩ := exec_scaleSetup P X Y hP hn tail r r0
  let words := fun j : Fin (n^2) => tape (keyTime n+(5*j.val+2))
  obtain ⟨z,loop,z0,z1,z4,z5,z6,out,rest⟩ := exec_decodeArray P X Y hP hn
    (dropTape tail (scaleTime n)) s words s0 s5 (fun i => by rw [mem]; exact query _ i.isLt)
  have same (j : ℕ) (hj : j < 1+2*n^2 ∨ 1+3*n^2 ≤ j) : z.mem j = r.mem j := by
    rw [rest j hj,mem]
  exact ⟨z,.seq first (.seq setup loop),z0,z1,z4.trans s4,z5,z6,
    fun i hi => (same _ (Or.inl (by omega))).trans (key i hi),
    fun i hi => (same _ (Or.inl (by omega))).trans (query i hi),
    out,r,first,same⟩

end XYSort.RAM
end

-- Solutions.RadixSetup
section
namespace XYSort.RAM.Count
open MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem clog_arg (n : ℕ) : Nat.clog 2 (n+2) = Nat.log 2 (n+1)+1 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (n+1))
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)))

theorem radixSetup_space (hn : 4 ≤ n) (hf : 15 ≤ P.factor) :
    1+6*n^2+2^(Nat.log 2 (n+1)+1) < radix P n ∧ 2^(Nat.log 2 (n+1)+1) ≤ n^2 := by
  have small : 2^(Nat.log 2 (n+1)+1) ≤ n^2 := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))).trans
      (by have := Nat.mul_le_mul_right n hn; rw [pow_two]; omega)
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have cap : 16*n^2 ≤ n^4 :=
    (Nat.mul_le_mul_right _ sq).trans_eq (pow_add n 2 2).symm
  exact ⟨(show 1+6*n^2+2^(Nat.log 2 (n+1)+1) ≤ n^4 by omega).trans_lt
    (radix_power_lt P n (by omega)),small⟩

private theorem radix_start (hn : 4 ≤ n) (fit : 1+6*n^2 < radix P n)
    (h0 : s.reg 0 = n) (h4 : s.reg 4 = sampleLength n) (h5 : s.reg 5 = scales n) :
    ∃ z, Exec P X Y tape (straight radixStart) s 5 z ∧ z.mem = s.mem ∧
      z.reg 0 = n ∧ z.reg 1 = n+2 ∧ z.reg 3 = 1 ∧
      z.reg 32 = s.reg 4 ∧ z.reg 33 = s.reg 5 ∧ ∀ i, 40 ≤ i → z.reg i = s.reg i := by
  have sq : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 < radix P n := by omega
  have h2 : 2 < radix P n := by omega
  have arg : n+2 < radix P n := by omega
  have len := sampleLength_le (by omega : 2 ≤ n)
  have sc : scales n ≤ n^2 := Nat.clog_le_of_le_pow (len.trans Nat.lt_two_pow_self.le)
  have f4 : s.reg 4 < radix P n := by omega
  have f5 : s.reg 5 < radix P n := by omega
  refine ⟨_,straight_exec P X Y radixStart tape s,rfl,h0,?_,?_,?_,?_,?_⟩
  · simp [radixStart,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt arg]
  · exact Nat.mod_eq_of_lt h1
  · simp [radixStart,calculate,Prim.eval,Data.write,Op.eval,Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt f4]
  · simp [radixStart,calculate,Prim.eval,Data.write,Op.eval,Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt f5]
  · intro i hi
    simp only [radixStart,calculate,Prim.eval,Data.write,show i ≠ 1 by omega,
      show i ≠ 3 by omega,show i ≠ 32 by omega,show i ≠ 33 by omega,if_false]

private def Layout (n : ℕ) (z : Data) :=
  Base n z ∧ Regs z (1+4*n^2) (1+6*n^2) (n^2) (2^(Nat.log 2 (n+1)+1)) 1 1 (1+5*n^2)

private theorem radix_layout (hn : 4 ≤ n) (fit : 1+6*n^2 < radix P n)
    (hk : 2^(Nat.log 2 (n+1)+1) < radix P n) (h0 : s.reg 0 = n)
    (h5 : s.reg 5 = Nat.log 2 (n+1)+1) :
    ∃ z, Exec P X Y tape (straight radixLayout) s 13 z ∧ z.mem = s.mem ∧
      Layout n z ∧ z.reg 6 = 0 ∧ z.reg 7 = n^2-1 ∧ ∀ i, 32 ≤ i → z.reg i = s.reg i := by
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have h1 : 1 < radix P n := by omega
  have h4 : 4 < radix P n := by omega
  have f2 : n^2 < radix P n := by omega
  have f4 : 4*n^2 < radix P n := by omega
  have fa : 1+4*n^2 < radix P n := by omega
  have fb : 1+5*n^2 < radix P n := by omega
  have addA : 1+4*n^2+n^2 = 1+5*n^2 := by omega
  have addB : 1+5*n^2+n^2 = 1+6*n^2 := by omega
  have dec : (n^2+radix P n-1) % radix P n = n^2-1 := by
    rw [show n^2+radix P n-1 = radix P n+(n^2-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y radixLayout tape s,rfl,?_,rfl,?_,?_⟩
  · simp (config := {decide := true}) only [Layout,Base,Regs,radixLayout,calculate,Prim.eval,
      Data.write,Op.eval,if_false,if_true,h0,h5,← pow_two,Nat.shiftLeft_eq,one_mul,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt fit,
      addA,addB,Nat.zero_mod,and_self]
  · simp (config := {decide := true}) only [radixLayout,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h0,← pow_two,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt f2,dec]
  · intro i hi
    simp only [radixLayout,calculate,Prim.eval,Data.write,show i ≠ 1 by omega,
      show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 9 by omega,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,if_false]

private theorem radix_fill (hn : 4 ≤ n) (fit : 1+6*n^2 < radix P n)
    (layout : Layout n s) (h6 : s.reg 6 = 0) (h7 : s.reg 7 = n^2-1) :
    ∃ z, Exec P X Y tape (rangeLoop 6 7 1 (straight radixFill)) s (5*n^2+2) z ∧
      Layout n z ∧ At z (1+4*n^2) (List.range (n^2)) ∧ Frame s z (1+4*n^2) (n^2) ∧
      ∀ i, 32 ≤ i → z.reg i = s.reg i := by
  let A := 1+4*n^2
  let I := fun (i : ℕ) (u : Data) => Layout n u ∧ Frame s u A (n^2) ∧
    (∀ j, 32 ≤ j → u.reg j = s.reg j) ∧ ∀ j < i, u.mem (A+j) = j
  have init : I 0 s :=
    ⟨layout,fun _ _ => rfl,fun _ _ => rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < n^2) (u : Data) (t : ℕ → Fin (radix P n))
      (u6 : u.reg 6 = 0+i) (u7 : u.reg 7 = 0+n^2-1) (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ z, Exec P X Y t (straight radixFill) u 2 z ∧ z.reg 6 = 0+i ∧
        z.reg 7 = 0+n^2-1 ∧ z.reg 1 = 1 ∧ I (i+1) (z.write (radix P n) 6 (0+i+1)) := by
    obtain ⟨lu,frame,regs,prev⟩ := inv
    have fa : A+i < radix P n := by unfold A; omega
    have ptr : u.reg 22 = A := lu.2.1
    let z := calculate P X Y t u radixFill
    have mem (p : ℕ) : z.mem p = if p = A+i then i else u.mem p := by
      simp (config := {decide := true}) only [z,radixFill,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,ptr,u6,Nat.zero_add,Nat.mod_eq_of_lt fa]
    refine ⟨z,straight_exec P X Y radixFill t u,u6,u7,u1,lu,?_,?_,?_⟩
    · intro p hp
      change z.mem p = _
      rw [mem,if_neg (by omega),frame p hp]
    · intro j hj
      simp only [z,radixFill,calculate,Prim.eval,Data.store,Data.write,
        show j ≠ 6 by omega,show j ≠ 8 by omega,if_false,regs j hj]
    · intro j hj
      change z.mem (A+j) = _
      rw [mem]
      by_cases h : j = i
      · rw [h,if_pos rfl]
      · rw [if_neg (by omega),prev j (by omega)]
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  obtain ⟨z,loop,_,_,_,lz,frame,regs,ids⟩ := exec_range P X Y tape s (straight radixFill)
    I 2 (cur := 6) (last := 7) (one := 1) (base := 0) (m := n^2)
    (by decide) (by decide) (by omega) (by omega) h6 (by omega) layout.1.2.1 init step
  refine ⟨z,loop,lz,?_,frame,regs⟩
  intro i hi
  rw [List.getElem_range]
  exact ids i (by simpa using hi)

/-- Prepare the random-key radix sort without changing the sampled keys,
query words, destinations, or registers reserved for the time limit. -/
theorem exec_radixSetup (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n)
    (h4 : s.reg 4 = sampleLength n) (h5 : s.reg 5 = scales n) :
    ∃ t ≤ 100*n^2, ∃ z, Exec P X Y tape radixSetup s t z ∧ Base n z ∧
      Regs z (1+4*n^2) (1+6*n^2) (n^2) (2^(Nat.log 2 (n+1)+1)) 1 1 (1+5*n^2) ∧
      At z (1+4*n^2) (List.range (n^2)) ∧ Frame s z (1+4*n^2) (n^2) ∧
      z.reg 32 = s.reg 4 ∧ z.reg 33 = s.reg 5 ∧ (∀ i, 40 ≤ i → z.reg i = s.reg i) := by
  obtain ⟨cap,small⟩ := radixSetup_space P hn hf
  have fit : 1+6*n^2 < radix P n := (Nat.le_add_right _ _).trans_lt cap
  have space : 2^(Nat.clog 2 (n+2))+1 < radix P n := by rw [clog_arg]; omega
  obtain ⟨r,start,rm,r0,r1,r3,r32,r33,rkeep⟩ := radix_start P X Y tape s hn fit h0 h4 h5
  let t₁ := dropTape tape 5
  obtain ⟨u,log,u5,ukeep,um⟩ := exec_logSetup P X Y t₁ r r1 r3 space
  rw [clog_arg] at u5
  let t₂ := dropTape t₁ (logTime (n+2))
  obtain ⟨v,setup,vm,lv,v6,v7,vkeep⟩ := radix_layout P X Y t₂ u hn fit (by omega)
    ((ukeep 0 (by decide) (by decide)).trans r0) u5
  obtain ⟨z,fill,lz,ids,frame,zkeep⟩ :=
    radix_fill P X Y (dropTape t₂ 13) v hn fit lv v6 v7
  have keep (j : ℕ) (hj : 32 ≤ j) : z.reg j = r.reg j :=
    (zkeep j hj).trans ((vkeep j hj).trans (ukeep j (by omega) (by omega)))
  refine ⟨5+(logTime (n+2)+(13+(5*n^2+2))),?_,z,.seq start (.seq log (.seq setup fill)),
    lz.1,lz.2,ids,?_,(keep 32 le_rfl).trans r32,(keep 33 (by decide)).trans r33,
    fun i hi => (keep i (by omega)).trans (rkeep i hi)⟩
  · have h := Nat.log_lt_self 2 (Nat.succ_ne_zero n)
    change Nat.log 2 (n+1) < n+1 at h
    have sq : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    rw [logTime,clog_arg]
    omega
  · intro i hi
    rw [frame i hi,vm,um,rm]

end XYSort.RAM.Count
end

-- Solutions.LabelSetup
section
namespace XYSort.RAM.Label
open MS Count
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (K : ℕ)
private def Layout (n K : ℕ) (z : Data) :=
  Base n z ∧ Regs z (1+2*n^2) (1+4*n^2) (n^2) K (1+3*n^2) 1 (1+n^2)

private theorem start_regs (hn : 4 ≤ n) (fit : 1+6*n^2 < radix P n)
    (h0 : s.reg 0 = n) (h32 : s.reg 32 = K) (hk : K ≤ n^2+1) :
    ∃ z, Exec P X Y tape (straight init) s 11 z ∧ z.mem = s.mem ∧
      Layout n K z ∧ z.reg 6 = 0 ∧ z.reg 7 = n^2-1 ∧ ∀ i, 32 ≤ i → z.reg i = s.reg i := by
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have h1 : 1 < radix P n := by omega
  have f2 : n^2 < radix P n := by omega
  have fk : K < radix P n := by omega
  have fb : 1+n^2 < radix P n := by omega
  have fa : 1+2*n^2 < radix P n := by omega
  have fe : 1+3*n^2 < radix P n := by omega
  have fd : 1+4*n^2 < radix P n := by omega
  have addA : 1+n^2+n^2 = 1+2*n^2 := by omega
  have addE : 1+2*n^2+n^2 = 1+3*n^2 := by omega
  have addD : 1+3*n^2+n^2 = 1+4*n^2 := by omega
  have dec : (n^2+radix P n-1) % radix P n = n^2-1 := by
    rw [show n^2+radix P n-1 = radix P n+(n^2-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y init tape s,rfl,?_,rfl,?_,?_⟩
  · simp (config := {decide := true}) only [Layout,Base,Regs,init,calculate,Prim.eval,
      Data.write,Op.eval,if_false,if_true,h0,h32,← pow_two,Nat.add_zero,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt fb,
      Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fe,Nat.mod_eq_of_lt fd,addA,addE,addD,
      Nat.zero_mod,and_self]
  · simp (config := {decide := true}) only [init,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h0,← pow_two,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt f2,dec]
  · intro i hi
    simp only [init,calculate,Prim.eval,Data.write,show i ≠ 1 by omega,
      show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 9 by omega,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,if_false]

private theorem fill_ids (hn : 4 ≤ n) (fit : 1+6*n^2 < radix P n)
    (layout : Layout n K s) (h6 : s.reg 6 = 0) (h7 : s.reg 7 = n^2-1) :
    ∃ z, Exec P X Y tape (rangeLoop 6 7 1 (straight radixFill)) s (5*n^2+2) z ∧
      Layout n K z ∧ At z (1+2*n^2) (List.range (n^2)) ∧ Frame s z (1+2*n^2) (n^2) ∧
      ∀ i, 32 ≤ i → z.reg i = s.reg i := by
  let A := 1+2*n^2
  let I := fun (i : ℕ) (u : Data) => Layout n K u ∧ Frame s u A (n^2) ∧
    (∀ j, 32 ≤ j → u.reg j = s.reg j) ∧ ∀ j < i, u.mem (A+j) = j
  have init : I 0 s :=
    ⟨layout,fun _ _ => rfl,fun _ _ => rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < n^2) (u : Data) (t : ℕ → Fin (radix P n))
      (u6 : u.reg 6 = 0+i) (u7 : u.reg 7 = 0+n^2-1) (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ z, Exec P X Y t (straight radixFill) u 2 z ∧ z.reg 6 = 0+i ∧
        z.reg 7 = 0+n^2-1 ∧ z.reg 1 = 1 ∧ I (i+1) (z.write (radix P n) 6 (0+i+1)) := by
    obtain ⟨lu,frame,regs,prev⟩ := inv
    have fa : A+i < radix P n := by unfold A; omega
    have ptr : u.reg 22 = A := lu.2.1
    let z := calculate P X Y t u radixFill
    have mem (p : ℕ) : z.mem p = if p = A+i then i else u.mem p := by
      simp (config := {decide := true}) only [z,radixFill,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,ptr,u6,Nat.zero_add,Nat.mod_eq_of_lt fa]
    refine ⟨z,straight_exec P X Y radixFill t u,u6,u7,u1,lu,?_,?_,?_⟩
    · intro p hp
      change z.mem p = _
      rw [mem,if_neg (by omega),frame p hp]
    · intro j hj
      simp only [z,radixFill,calculate,Prim.eval,Data.store,Data.write,
        show j ≠ 6 by omega,show j ≠ 8 by omega,if_false,regs j hj]
    · intro j hj
      change z.mem (A+j) = _
      rw [mem]
      by_cases h : j = i
      · rw [h,if_pos rfl]
      · rw [if_neg (by omega),prev j (by omega)]
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  obtain ⟨z,loop,_,_,_,lz,frame,regs,ids⟩ := exec_range P X Y tape s (straight radixFill)
    I 2 (cur := 6) (last := 7) (one := 1) (base := 0) (m := n^2)
    (by decide) (by decide) (by omega) (by omega) h6 (by omega) layout.1.2.1 init step
  refine ⟨z,loop,lz,?_,frame,regs⟩
  intro i hi
  rw [List.getElem_range]
  exact ids i (by simpa using hi)

theorem setup_stable (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n)
    (h32 : s.reg 32 = K) (hk' : K ≤ n^2+1) :
    ∃ t ≤ 100*n^2, ∃ z, ∃ xs : List (Cell n), Exec P X Y tape setup s t z ∧ MS.Base n z ∧
      Count.Regs z (1+2*n^2) (1+4*n^2) (n^2) K (1+3*n^2) 1 (1+n^2) ∧
      MS.Arr z (1+2*n^2) xs ∧ xs.length = n^2 ∧ xs.Nodup ∧
      (∀ i, z.mem (1+3*n^2+i) = s.mem (1+3*n^2+i)) ∧ (∀ i, 32 ≤ i → z.reg i = s.reg i) := by
  have fit : 1+6*n^2 < radix P n := (Nat.le_add_right _ _).trans_lt (radixSetup_space P hn hf).1
  obtain ⟨u,start,mem,layout,r6,r7,keep⟩ := start_regs P X Y tape s K hn fit h0 h32 hk'
  obtain ⟨z,loop,⟨base,regs⟩,ids,frame,st⟩ :=
    fill_ids P X Y (dropTape tape 11) u K hn fit layout r6 r7
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  refine ⟨11+(5*n^2+2),by omega,z,List.ofFn (indexCell n).symm,
    .seq start loop,base,regs,?_,List.length_ofFn,
    List.nodup_ofFn_ofInjective (indexCell n).symm.injective,?_,
    fun i hi => (st i hi).trans (keep i hi)⟩
  · intro i hi
    rw [List.getElem_ofFn,Equiv.apply_symm_apply]
    rw [ids i (by simpa using hi),List.getElem_range]
  · intro i
    rw [frame _ (.inr (by omega)),mem]

theorem setup_correct (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n)
    (h32 : s.reg 32 = K) (_hk : 0 < K) (hk' : K ≤ n^2+1) :
    ∃ t ≤ 100*n^2, ∃ z, ∃ xs : List (Cell n), Exec P X Y tape setup s t z ∧ MS.Base n z ∧
      Count.Regs z (1+2*n^2) (1+4*n^2) (n^2) K (1+3*n^2) 1 (1+n^2) ∧
      MS.Arr z (1+2*n^2) xs ∧ xs.length = n^2 ∧ xs.Nodup ∧
      (∀ i, z.mem (1+3*n^2+i) = s.mem (1+3*n^2+i)) := by
  obtain ⟨t,ht,z,xs,ex,base,regs,arr,len,nd,labels,_⟩ :=
    setup_stable P X Y tape s K hn hf h0 h32 hk'
  exact ⟨t,ht,z,xs,ex,base,regs,arr,len,nd,labels⟩

end XYSort.RAM.Label
end

-- Solutions.LabelLists
section
namespace XYSort.RAM.Label
open Finset
variable {n d M : ℕ} [NeZero d] (x : Cell n → Fin d) (a : Cell n → ℕ)
    (xs : List (Cell n))
/-- Each list groups the nonsampled cells of one bucket with its sampled
right boundary, preserving the input order within that group. -/
def parts : List (List (Cell n)) :=
  (List.range (sampleSize x + 1)).map fun i => xs.filter (fun p => sampleRank x a p == i)

theorem parts_length : (parts x a xs).length = sampleSize x + 1 := by
  rw [parts,List.length_map,List.length_range]

theorem parts_lt :
    (parts x a xs).Pairwise (fun l r => ∀ p ∈ l, ∀ q ∈ r, a p < a q) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_lt_range.imp
  intro i j h p hp q hq
  have hi := beq_iff_eq.mp (List.mem_filter.mp hp).2
  have hj := beq_iff_eq.mp (List.mem_filter.mp hq).2
  rw [← hi,← hj] at h
  exact lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)

theorem parts_perm (nd : xs.Nodup) : (parts x a xs).flatten.Perm xs := by
  have full : (parts x a xs).flatten.Nodup := by
    apply List.pairwise_flatten.mpr
    constructor
    · intro l hl
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
      exact nd.filter _
    · apply (parts_lt x a xs).imp
      exact fun h p hp q hq he => (h p hp q hq).ne (congrArg a he)
  apply (List.perm_ext_iff_of_nodup full nd).mpr
  intro p
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l,hl,hp⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (List.mem_filter.mp hp).1
  · intro hp
    have hi := List.mem_range.mpr (Nat.lt_succ_of_le (sampleRank_le_size x a p))
    exact ⟨_,List.mem_map.mpr ⟨_,hi,rfl⟩,List.mem_filter.mpr ⟨hp,beq_self_eq_true _⟩⟩

/-- The size bound counts at most one sampled boundary per bucket. It
also covers the final bucket, whose boundary is absent. -/
theorem parts_spec (ha : Function.Injective a) (nd : xs.Nodup)
    (small : ∀ i, (bucket x a i).card ≤ M) :
    (parts x a xs).flatten.Perm xs ∧
    (∀ l ∈ parts x a xs, l.length ≤ M+1) ∧
    (parts x a xs).Pairwise (fun l r => ∀ p ∈ l, ∀ q ∈ r, a p ≤ a q) := by
  refine ⟨parts_perm x a xs nd,?_,(parts_lt x a xs).imp ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    let f := fun p => sampleRank x a p == i
    have sub : (xs.filter f).toFinset ⊆ bucket x a i ∪ rightBoundary x a i := by
      intro p hp
      have eq : sampleRank x a p = i :=
        beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
      by_cases h : x p = 0
      · exact mem_union_right _ (mem_rightBoundary.mpr ⟨h,eq⟩)
      · exact mem_union_left _ (mem_bucket.mpr ⟨h,eq⟩)
    rw [← List.toFinset_card_of_nodup (nd.filter f)]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (small i) (rightBoundary_card ha x i)))
  · exact fun h p hp q hq => (h p hp q hq).le

end XYSort.RAM.Label
end

-- Solutions.LabelBridge
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
def ids (xs : List (Cell n)) := xs.map fun p => (indexCell n p).val

@[simp] theorem ids_length (xs : List (Cell n)) : (ids xs).length = xs.length :=
  List.length_map _

theorem at_iff (s : Data) (b : ℕ) (xs : List (Cell n)) :
    Count.At s b (ids xs) ↔ MS.Arr s b xs := by
  constructor
  · intro h i hi
    simpa only [ids,List.getElem_map] using h i (by simpa using hi)
  · intro h i hi
    simpa only [ids,List.getElem_map] using h i (by simpa using hi)

variable (x : Cell n → Fin d) (a : Cell n → ℕ) (xs : List (Cell n)) (k : ℕ → ℕ)
    (hk : ∀ p, k (indexCell n p).val = sampleRank x a p)
include hk
private theorem bins_take (m : ℕ) (hm : m ≤ sampleSize x+1) :
    Count.bins (ids xs) (Count.digit k 1 (sampleSize x+1)) m =
      ids ((parts x a xs).take m).flatten := by
  rw [Count.bins,ids,ids,parts,← List.map_take,List.take_range,min_eq_left hm,
    ← List.flatMap_def,List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [List.filter_map]
  have eq : (fun i => Count.digit k 1 (sampleSize x+1) i == j) ∘
      (fun p => (indexCell n p).val) = (fun p => sampleRank x a p == j) := by
    funext p
    simp only [Function.comp_apply,Count.digit,hk,Nat.div_one,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (sampleRank_le_size x a p))]
  rw [eq]

theorem bins_eq :
    Count.bins (ids xs) (Count.digit k 1 (sampleSize x+1)) (sampleSize x+1) =
      ids (parts x a xs).flatten := by
  rw [bins_take x a xs k hk _ le_rfl,List.take_of_length_le (parts_length x a xs).le]

theorem prefix_eq (i : ℕ) (hi : i < sampleSize x+1) :
    (∑ j ∈ range (i+1), Count.hits (ids xs) (Count.digit k 1 (sampleSize x+1)) j) =
      (((parts x a xs).take (i+1)).flatten).length := by
  rw [← Count.bins_length,bins_take x a xs k hk (i+1) hi,ids_length]

end XYSort.RAM.Label
end

-- Solutions.CountEnds
section
namespace XYSort.RAM.Count
open Finset MS
namespace Ends
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem scatter_setup {a m : ℕ} (hp : 0 < m) (fit : a+m < radix P n)
    (h1 : s.reg 1 = 1) (h9 : s.reg 9 = 0) (h22 : s.reg 22 = a) (h24 : s.reg 24 = m) :
    ∃ z, Exec P X Y tape (straight scatterSetup) s 3 z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ z.reg 2 = a ∧ z.reg 3 = a+m-1 := by
  have fa : a < radix P n := by omega
  have dec : (a+m+radix P n-1) % radix P n = a+m-1 := by
    rw [show a+m+radix P n-1 = radix P n+(a+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y scatterSetup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [scatterSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,if_false]
  · simp (config := {decide := true}) only [scatterSetup,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h1,h9,h22,h24,add_zero,Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt fit,dec,and_self]

private theorem scatter_step {d K e w x out : ℕ} {k : ℕ → ℕ}
    (h1 : s.reg 1 = 1) (h23 : s.reg 23 = d) (h25 : s.reg 25 = K)
    (h26 : s.reg 26 = e) (h27 : s.reg 27 = w)
    (read : s.mem (s.reg 2) = x) (key : s.mem (e+x) = k x)
    (ptr : s.mem (d+digit k w K x) = out)
    (fit : d+K < radix P n) (hk : 0 < K) (fx : e+x < radix P n)
    (fk : k x < radix P n) (fo : out+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight scatterBody) s 10 z ∧
      (∀ j, j < 4 ∨ 6 < j → z.reg j = s.reg j) ∧
      ∀ p, z.mem p = if p = d+digit k w K x then out+1 else
        if p = out then x else s.mem p := by
  have xx : x < radix P n := by omega
  have div := (Nat.div_le_self (k x) w).trans_lt fk
  have idx : digit k w K x < K := Nat.mod_lt _ hk
  have fd : d+digit k w K x < radix P n := by omega
  have fi : digit k w K x < radix P n := by omega
  have outFit : out < radix P n := by omega
  refine ⟨_,straight_exec P X Y scatterBody tape s,?_,?_⟩
  · intro j hj
    simp only [scatterBody,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
  · intro p
    unfold digit at fd fi ptr ⊢
    simp (config := {decide := true}) only [scatterBody,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,h1,h23,h25,h26,h27,read,key,ptr,
      Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt fx,Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt div,
      Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt outFit,Nat.mod_eq_of_lt fo]

private theorem scatter_hits (xs : List ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < xs.length) (j : ℕ) :
    hits (xs.take (i+1)) f j = hits (xs.take i) f j + if f xs[i] = j then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [hits,List.filter_append,List.length_append]
  by_cases h : f xs[i] = j <;> simp [h]

private theorem scatter_done (z : Data) (b : ℕ) (f : ℕ → ℕ) (xs ys : List ℕ)
    (len : ys.length = xs.length) (inj : Function.Injective (pos xs f))
    (spec : ∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i])
    (done : ∀ i : Fin xs.length, i.val < xs.length → z.mem (b+pos xs f i) = xs[i]) :
    At z b ys := by
  have valid (i : Fin xs.length) : pos xs f i < xs.length := by
    rw [← len]
    exact (spec i).choose
  let dst : Fin xs.length → Fin xs.length := fun i => ⟨pos xs f i,valid i⟩
  have inj' : Function.Injective dst := fun _ _ e => inj (congrArg Fin.val e)
  intro j hj
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj' ⟨j,by omega⟩
  have he : pos xs f i = j := congrArg Fin.val hi
  subst j
  exact (done i i.isLt).trans (spec i).choose_spec.symm

private def ScatterFrame (s z : Data) (d K b m : ℕ) :=
  ∀ p, (p < d ∨ d+K ≤ p) → (p < b ∨ b+m ≤ p) → z.mem p = s.mem p

private def ScatterInv (s : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) (u : Data) :=
  Stable s u 21 ∧ ScatterFrame s u d K b xs.length ∧
  Table u d K (fun j => b + (∑ t ∈ range j, hits xs f t) + hits (xs.take i) f j) ∧
  ∀ j : Fin xs.length, j.val < i → u.mem (b+pos xs f j) = xs[j]

private theorem scatter_update (u z : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (i : ℕ) (hi : i < xs.length) (sep : Apart d K b xs.length)
    (lt : f xs[i] < K) (valid : ∀ j, pos xs f j < xs.length)
    (inj : Function.Injective (pos xs f)) (inv : ScatterInv s d K b xs f i u)
    (reg : ∀ j, j < 4 ∨ 6 < j → z.reg j = u.reg j)
    (mem : ∀ p, z.mem p = if p = d+f xs[i] then b+pos xs f ⟨i,hi⟩+1 else
        if p = b+pos xs f ⟨i,hi⟩ then xs[i] else u.mem p) (B a : ℕ) :
    ScatterInv s d K b xs f (i+1) (z.write B 2 (a+i+1)) := by
  obtain ⟨keep,frame,tab,done⟩ := inv
  unfold Apart at sep
  have good := valid ⟨i,hi⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact (show (z.write B 2 (a+i+1)).reg j = z.reg j from if_neg (by omega)).trans
      ((reg j (by omega)).trans (keep j hj))
  · intro p hp hq
    change z.mem p = s.mem p
    rw [mem,if_neg (by omega),if_neg (by omega),frame p hp hq]
  · intro j hj
    change z.mem (d+j) = _
    dsimp only
    rw [mem,scatter_hits xs f hi j]
    by_cases h : f xs[i] = j
    · subst j
      rw [if_pos rfl,if_pos rfl]
      simp only [pos,Nat.add_assoc]
      rfl
    · rw [if_neg (by omega),if_neg (by omega),tab j hj,if_neg h,add_zero]
  · intro j hj
    change z.mem (b+pos xs f j) = xs[j]
    have vj := valid j
    rw [mem,if_neg (by omega)]
    by_cases h : j = ⟨i,hi⟩
    · subst j
      rw [if_pos rfl]
      rfl
    · have ne := inj.ne h
      have ne' : j.val ≠ i := fun e => h (Fin.ext e)
      rw [if_neg (by omega),done j (by omega)]

private theorem scatter_ends :
    ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs ys : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    let f := digit k w K
    Table s d K (fun i => b+∑ j ∈ range i, hits xs f j) →
    ys.length = xs.length → Function.Injective (pos xs f) →
    (∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i]) →
    ∃ t ≤ 50*(xs.length+1), ∃ z, Exec P X Y tape scatterCmd s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧ At z b ys ∧
      Table z d K (fun i => b + ∑ j ∈ range (i+1), hits xs f j) := by
  intro n P X Y tape s a d K e w b k xs ys ha hd hb hk _ _ sepD sepB sep keyFit
    base regs src keys f table len inj spec
  obtain ⟨_,h1,h9⟩ := base
  obtain ⟨h22,h23,h24,h25,h26,h27,_⟩ := regs
  by_cases empty : xs.length = 0
  · refine ⟨1,by omega,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
    · intro i hi
      omega
    · intro j hj
      rw [table j hj]
      have empty' := List.length_eq_zero_iff.mp empty
      simp [empty',hits]
  have valid (j : Fin xs.length) : pos xs f j < xs.length :=
    (spec j).choose.trans_eq len
  obtain ⟨r,setup,rm,rs,r2,r3⟩ := scatter_setup P X Y (dropTape tape 1) s
    (by omega) ha h1 h9 h22 h24
  let I := ScatterInv s d K b xs f
  have init : I 0 r := by
    refine ⟨rs,fun p _ _ => congrFun rm p,?_,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj
    rw [rm,table j hj]
    simp [hits]
  have step (i : ℕ) (hi : i < xs.length) (u : Data) (t : ℕ → Fin (radix P n))
      (u2 : u.reg 2 = a+i) (u3 : u.reg 3 = a+xs.length-1)
      (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ z, Exec P X Y t (straight scatterBody) u 10 z ∧
        z.reg 2 = a+i ∧ z.reg 3 = a+xs.length-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (a+i+1)) := by
    have stable := inv.1
    have frame := inv.2.1
    have tab := inv.2.2.1
    have lt : f xs[i] < K := Nat.mod_lt _ hk
    obtain ⟨fx,fk,kD,kB⟩ := keyFit xs[i] (List.getElem_mem hi)
    have read : u.mem (u.reg 2) = xs[i] := by
      unfold Apart at sepD sepB
      rw [u2,frame _ (by omega) (by omega),src i hi]
    have key : u.mem (e+xs[i]) = k xs[i] :=
      (frame _ kD kB).trans (keys _ (List.getElem_mem hi))
    have ptr : u.mem (d+f xs[i]) = b+pos xs f ⟨i,hi⟩ := by
      rw [tab _ lt]
      dsimp only [pos]
      rw [Nat.add_assoc]
      rfl
    have fo : b+pos xs f ⟨i,hi⟩+1 < radix P n := by
      have := valid ⟨i,hi⟩
      omega
    obtain ⟨z,hz,keep,mem⟩ := scatter_step P X Y t u u1
      ((stable 23 (by decide)).trans h23) ((stable 25 (by decide)).trans h25)
      ((stable 26 (by decide)).trans h26) ((stable 27 (by decide)).trans h27)
      read key ptr hd hk fx fk fo
    exact ⟨z,hz,(keep _ (by decide)).trans u2,(keep _ (by decide)).trans u3,
      (keep _ (by decide)).trans u1,
      scatter_update s u z d K b xs f i hi sep lt valid inj inv keep mem _ _⟩
  obtain ⟨z,loop,_,_,_,stable,frame,tab,done⟩ :=
    exec_range P X Y (dropTape (dropTape tape 1) 3) r (straight scatterBody) I 10
      (cur := 2) (last := 3) (one := 1) (base := a) (m := xs.length)
      (by decide) (by decide) (by omega) ha r2 r3 ((rs 1 (by decide)).trans h1) init step
  refine ⟨1+(3+((10+3)*xs.length+2))+1,by omega,z,.ifFalse (by omega) (.seq setup loop),
    stable,frame,scatter_done z b f xs ys len inj spec done,?_⟩
  intro j hj
  rw [tab j hj]
  simp only [List.take_length,Finset.sum_range_succ,Nat.add_assoc]

private theorem retained {s z : Data} {n a d K e w b : ℕ} {k : ℕ → ℕ} {xs : List ℕ}
    (sep : Apart a xs.length d K)
    (safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x)
    (base : Base n s) (regs : Regs s a d xs.length K e w b)
    (ids : At s a xs) (keys : Keys s e k xs) (keep : Stable s z 21) (fr : Frame s z d K) :
    Base n z ∧ Regs z a d xs.length K e w b ∧ At z a xs ∧ Keys z e k xs := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨(keep 0 (by decide)).trans base.1, (keep 1 (by decide)).trans base.2.1,
      (keep 9 (by decide)).trans base.2.2⟩
  · unfold Regs
    rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
      keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
    exact regs
  · intro i hi
    exact (fr _ (by unfold Apart at sep; omega)).trans (ids i hi)
  · exact fun x hx => (fr _ (safe x hx)).trans (keys x hx)

end Ends
/-- Stable digit pass with the end address of every bucket, including
empty buckets, available in the directory. -/
theorem digit_ends_correct :
    ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    ∃ t ≤ 100*(xs.length+K+2), ∃ z, Exec P X Y tape (digitCmd scatterCmd) s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧
      At z b (bins xs (digit k w K) K) ∧
      Table z d K (fun i => b + ∑ j ∈ range (i+1), hits xs (digit k w K) j) := by
  intro n P X Y tape s a d K e w b k xs ha hd hb hp hw hw' ad ab db space base regs ids keys
  let f := digit k w K
  obtain ⟨total,perm,inj,locations⟩ := bins_spec xs f K (fun _ _ => Nat.mod_lt _ hp)
  have safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x := fun x hx => (space x hx).2.2.1
  obtain ⟨i,ic,u,clear,us,uf,zero⟩ :=
    clear_correct P X Y tape s d K hd hp base regs.2.1 regs.2.2.2.1
  obtain ⟨ub,ur,ui,uk⟩ := Ends.retained ad safe base regs ids keys us uf
  obtain ⟨j,jc,v,count,vs,vf,counts⟩ :=
    count_correct P X Y (dropTape tape i) u a d K e w b k xs ha hd hp hw hw' ad
      (fun x hx => ⟨(space x hx).1,(space x hx).2.1,safe x hx⟩) ub ur ui uk zero
  obtain ⟨vb,vr,vi,vk⟩ := Ends.retained ad safe ub ur ui uk vs vf
  let tape' := dropTape (dropTape tape i) j
  obtain ⟨l,lc,r,prefixRun,rs,rf,ptrs⟩ :=
    prefix_correct P X Y tape' v d K b xs.length (hits xs f) hd hb hp vb
      vr.2.1 vr.2.2.2.1 vr.2.2.2.2.2.2 counts total
  obtain ⟨rb,rr,ri,rk⟩ := Ends.retained ad safe vb vr vi vk rs rf
  obtain ⟨m,mc,z,run,zs,zf,out,ends⟩ :=
    Ends.scatter_ends P X Y (dropTape tape' l) r a d K e w b k xs (bins xs f K) ha hd hb hp hw hw' ad ab db
      space rb rr ri rk ptrs perm.length_eq inj locations
  refine ⟨i+(j+(l+m)),by omega,z,.seq clear (.seq count (.seq prefixRun run)),?_,?_,out,ends⟩
  · intro x hx
    rw [zs x hx,rs x hx,vs x hx,us x hx]
  · intro x hx hy
    rw [zf x hx hy,rf x hx,vf x hx,uf x hx]

end XYSort.RAM.Count
end

-- Solutions.SortParts
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Ends (s : Data) (d a : ℕ) (ls : List (List (Cell n))) :=
  ∀ i (_ : i < ls.length), s.mem (d+i) = a + ((ls.take (i+1)).flatten).length

private def PartRegs (s : Data) (a b d m : ℕ) : Prop :=
  s.reg 28 = a ∧ s.reg 29 = b ∧ s.reg 30 = d ∧ s.reg 31 = m

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem exec_partsInit {a b d m : ℕ} (base : Base n s)
    (regs : s.reg 28 = a ∧ s.reg 22 = b ∧ s.reg 23 = d ∧ s.reg 25 = m)
    (fb : b < radix P n) (fd : d < radix P n) (fm : m < radix P n) :
    ∃ z, Exec P X Y tape (straight partsInit) s 3 z ∧
      Base n z ∧ z.mem = s.mem ∧ PartRegs z a b d m := by
  obtain ⟨r28,r22,r23,r25⟩ := regs
  refine ⟨_,straight_exec P X Y partsInit tape s,base,rfl,?_⟩
  simp (config := {decide := true}) only [partsInit,PartRegs,calculate,Prim.eval,Data.write,
    Op.eval,if_true,if_false,base.2.2,r28,r22,r23,r25,add_zero,Nat.mod_eq_of_lt fb,
    Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt fm,and_self]

private theorem exec_prepPart {a b d m k : ℕ} (base : Base n s)
    (regs : PartRegs s a b d (m+1)) (next : s.mem d = a+k)
    (fa : a+k < radix P n) (fb : b+k < radix P n) (fd : d+(m+1) < radix P n) :
    ∃ z, Exec P X Y tape (straight prepPart) s 8 z ∧
      Base n z ∧ z.mem = s.mem ∧ PartRegs z (a+k) (b+k) (d+1) m ∧
      RoundRegs z a b k 1 := by
  obtain ⟨r28,r29,r30,r31⟩ := regs
  have pa : a < radix P n := by omega
  have pb : b < radix P n := by omega
  have pd : d+1 < radix P n := by omega
  have p1 : 1 < radix P n := by omega
  have width : (a+k+radix P n-a) % radix P n = k := by
    rw [show a+k+radix P n-a = radix P n+k by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have rem : (m+1+radix P n-1) % radix P n = m := by
    rw [show m+1+radix P n-1 = radix P n+m by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y prepPart tape s,base,rfl,?_⟩
  simp (config := {decide := true}) only [prepPart,PartRegs,RoundRegs,calculate,Prim.eval,
    Data.write,Op.eval,if_true,if_false,base.2.2,base.2.1,r28,r29,r30,r31,next,add_zero,
    Nat.mod_eq_of_lt pa,Nat.mod_eq_of_lt pb,Nat.mod_eq_of_lt pd,Nat.mod_eq_of_lt p1,
    Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,width,rem,and_self]

private theorem parts_split {a : ℕ} {xs ys : List (Cell n)} (h : Arr s a (xs ++ ys)) :
    Arr s a xs ∧ Arr s (a+xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at hh
  · intro i hi
    have hh := h (xs.length+i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hh

private theorem parts_join {a : ℕ} {xs ys : List (Cell n)}
    (hx : Arr s a xs) (hy : Arr s (a+xs.length) ys) : Arr s a (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega),show a+i = a+xs.length+(i-xs.length) by omega]
    exact hy _ (by omega)

private theorem parts_cost {t u k m r M : ℕ}
    (ht : t ≤ (160*k+16)*(Nat.log 2 k+1)+2)
    (hu : u ≤ 200*(m+r)*(Nat.log 2 M+1)+2) (hk : k ≤ M) :
    1+(8+t)+1+u ≤ 200*(k+m+(r+1))*(Nat.log 2 M+1)+2 := by
  have lg := Nat.log_mono_right (b := 2) hk
  have h := Nat.mul_le_mul_left (160*k+16)
    (show Nat.log 2 k+1 ≤ Nat.log 2 M+1 by omega)
  rw [show 200*(k+m+(r+1)) = (160*k+16) + 200*(m+r) + (40*k+184) by omega,
    Nat.add_mul, Nat.add_mul]
  have low := Nat.le_mul_of_pos_right (40*k+184) (by omega : 0 < Nat.log 2 M+1)
  omega

private theorem exec_partsLoop (ls : List (List (Cell n))) (a b d M : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+ls.flatten.length < radix P n)
    (sb : b+ls.flatten.length < radix P n) (sd : d+ls.length < radix P n)
    (sw : 4*ls.flatten.length < radix P n) (ab : Apart a ls.flatten.length b ls.flatten.length)
    (ad : Apart a ls.flatten.length d ls.length) (bd : Apart b ls.flatten.length d ls.length)
    (base : Base n s) (regs : PartRegs s a b d ls.length)
    (arr : Arr s a ls.flatten) (ends : Ends s d a ls)
    (small : ∀ l ∈ ls, l.length ≤ M)
    (ordered : ls.Pairwise (fun l r => ∀ p ∈ l, ∀ q ∈ r, trueRank X Y p ≤ trueRank X Y q)) :
    ∃ t ≤ 200*(ls.flatten.length+ls.length)*(Nat.log 2 M+1)+2, ∃ z ys,
      Exec P X Y tape partsLoop s t z ∧ Outside s z a b ls.flatten.length ∧
      Arr z a ys ∧ ys.Perm ls.flatten ∧ Sorted X Y ys := by
  induction ls generalizing tape s a b d with
  | nil =>
    have stop : ¬s.reg 1 ≤ s.reg 31 := by rw [base.2.1,regs.2.2.2]; simp
    exact ⟨2,by simp,s,[],.whileFalse stop,fun _ _ _ => rfl,arr,.refl _,by simp [Sorted]⟩
  | cons l ls ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Apart] at sa sb sd sw ab ad bd arr regs ⊢
    have go : s.reg 1 ≤ s.reg 31 := by rw [base.2.1,regs.2.2.2]; omega
    have next : s.mem d = a+l.length := by simpa using ends 0 (by simp)
    obtain ⟨u,first,ub,um,up,ur⟩ :=
      exec_prepPart P X Y (dropTape tape 1) s base regs next (by omega) (by omega) sd
    obtain ⟨head,rest⟩ := parts_split s arr
    obtain ⟨t,tc,v,xs,run,vs,vf,out,perm,sorted⟩ :=
      sort_correct P X Y (dropTape (dropTape tape 1) 8) u l a b space
        (by omega) (by omega) (by omega) (by unfold Apart; omega) ub ur
        (fun i hi => by rw [um]; exact head i hi)
    have vb : Base n v := ⟨(vs 0 (by decide)).trans ub.1,
      (vs 1 (by decide)).trans ub.2.1,(vs 9 (by decide)).trans ub.2.2⟩
    have vp : PartRegs v (a+l.length) (b+l.length) (d+1) ls.length := by
      unfold PartRegs
      rw [vs 28 (by decide),vs 29 (by decide),vs 30 (by decide),vs 31 (by decide)]
      exact up
    have va : Arr v (a+l.length) ls.flatten := by
      intro i hi
      rw [vf _ (by omega) (by omega),um]
      exact rest i hi
    have ve : Ends v (d+1) (a+l.length) ls := by
      intro i hi
      rw [vf _ (by omega) (by omega),um,show d+1+i = d+(i+1) by omega]
      have old := ends (i+1) (by simp [hi])
      simpa only [List.take_succ_cons,List.flatten_cons,List.length_append,Nat.add_assoc] using old
    obtain ⟨cross,tailOrd⟩ := List.pairwise_cons.mp ordered
    obtain ⟨k,kc,z,ys,loop,zf,za,zp,zs⟩ :=
      ih (dropTape tape (1+(8+t)+1)) v (a+l.length) (b+l.length) (d+1)
        (by omega) (by omega) (by omega) (by omega)
        (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
        vb vp va ve (fun j hj => small j (List.mem_cons_of_mem _ hj)) tailOrd
    refine ⟨_,parts_cost tc kc (small l (by simp)),z,xs ++ ys,.whileTrue go (.seq first run) loop,
      ?_,?_,perm.append zp,?_⟩
    · intro i hi hj
      rw [zf i (by omega) (by omega),vf i (by omega) (by omega),um]
    · apply parts_join
      · intro i hi
        rw [perm.length_eq] at hi
        rw [zf _ (by omega) (by omega)]
        exact out i (by rwa [perm.length_eq])
      · rwa [perm.length_eq]
    · refine List.pairwise_append.mpr ⟨sorted,zs,?_⟩
      intro p hp q hq
      obtain ⟨r,hr,hqr⟩ := List.mem_flatten.mp (zp.mem_iff.mp hq)
      exact cross r hr p (perm.mem_iff.mp hp) q hqr

theorem sort_parts (ls : List (List (Cell n))) (a b d M : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+ls.flatten.length < radix P n)
    (sb : b+ls.flatten.length < radix P n) (sd : d+ls.length < radix P n)
    (sw : 4*ls.flatten.length < radix P n) (ab : Apart a ls.flatten.length b ls.flatten.length)
    (ad : Apart a ls.flatten.length d ls.length) (bd : Apart b ls.flatten.length d ls.length)
    (base : Base n s)
    (regs : s.reg 28 = a ∧ s.reg 22 = b ∧ s.reg 23 = d ∧ s.reg 25 = ls.length)
    (arr : Arr s a ls.flatten) (ends : Ends s d a ls)
    (small : ∀ l ∈ ls, l.length ≤ M)
    (ordered : ls.Pairwise (fun l r => ∀ p ∈ l, ∀ q ∈ r, trueRank X Y p ≤ trueRank X Y q)) :
    ∃ t ≤ 300*(ls.flatten.length+ls.length+1)*(Nat.log 2 M+1), ∃ z ys,
      Exec P X Y tape sortParts s t z ∧ Arr z a ys ∧ ys.Perm ls.flatten ∧ Sorted X Y ys := by
  obtain ⟨u,setup,ub,um,up⟩ :=
    exec_partsInit P X Y tape s base regs (by omega) (by omega) (by omega)
  obtain ⟨t,tc,z,ys,loop,_,post⟩ := exec_partsLoop P X Y (dropTape tape 3) u ls a b d M
    space sa sb sd sw ab ad bd ub up
    (fun i hi => by rw [um]; exact arr i hi)
    (fun i hi => by rw [um]; exact ends i hi) small ordered
  refine ⟨3+t,?_,z,ys,.seq setup loop,post⟩
  rw [Nat.mul_succ 300,Nat.add_mul]
  have h := Nat.mul_le_mul_right (Nat.log 2 M+1)
    (show 200*(ls.flatten.length+ls.length) ≤ 300*(ls.flatten.length+ls.length) by omega)
  omega

end XYSort.RAM.MS
end

-- Solutions.CheckCells
section
namespace XYSort.RAM
variable {n : ℕ}
/-- All IDs are valid, and the order is strictly increasing with ties
broken by the row-major index. -/
def StrictReady (X Y : Fin n → ℝ) (s : Data) : Prop :=
  ∃ f : Fin (n^2) → Cell n, StrictMono (trueRank X Y ∘ f) ∧
    ∀ i, s.mem (1+n^2+i.val) = (indexCell n (f i)).val

namespace Validate
variable (X Y : Fin n → ℝ)
def atID (m : ℕ → ℕ) (i : ℕ) (q : Cell n) := m (1+n^2+i) = (indexCell n q).val

def Good (m : ℕ → ℕ) (i : ℕ) :=
  ∃ q : Cell n, atID m i q ∧
    ∀ j, i = j+1 → ∀ p, atID m j p → trueRank X Y p < trueRank X Y q

def Before (m : ℕ → ℕ) (i : ℕ) := ∀ j < i, Good X Y m j

theorem unique {m : ℕ → ℕ} {i : ℕ} {p q : Cell n} (hp : atID m i p)
    (hq : atID m i q) : p = q :=
  (indexCell n).injective (Fin.ext (hp.symm.trans hq))

theorem before_succ (m : ℕ → ℕ) (i : ℕ) :
    Before X Y m (i+1) ↔ Before X Y m i ∧ Good X Y m i := by
  exact ⟨fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩,
    fun h j hj => by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|eq
      · exact h.1 j lt
      · exact eq.symm ▸ h.2⟩

theorem good_succ {m : ℕ → ℕ} {i : ℕ} {p q : Cell n}
    (hp : atID m i p) (hq : atID m (i+1) q) :
    Good X Y m (i+1) ↔ trueRank X Y p < trueRank X Y q := by
  constructor
  · rintro ⟨d,hd,h⟩
    rw [← unique hd hq]
    exact h _ rfl _ hp
  · intro h
    refine ⟨q,hq,?_⟩
    intro j hj b hb
    obtain rfl : i = j := by omega
    rwa [unique hb hp]

private theorem strict_of_adjacent {l : ℕ} (f : Fin l → ℕ)
    (h : ∀ i j, j.val = i.val+1 → f i < f j) : StrictMono f := by
  cases l with
  | zero => intro i; exact Fin.elim0 i
  | succ l => exact Fin.strictMono_iff_lt_succ.mpr (fun i => h _ _ rfl)

theorem before_all (s : Data) : Before X Y s.mem (n^2) ↔ StrictReady X Y s := by
  constructor
  · intro h
    choose f valid adj using fun i : Fin (n^2) => h i i.isLt
    exact ⟨f,strict_of_adjacent _ (fun i j he => adj j _ he (f i) (valid i)),valid⟩
  · rintro ⟨f,h,eq⟩ i hi
    refine ⟨f ⟨i,hi⟩,eq ⟨i,hi⟩,?_⟩
    intro j hj p hp
    have hji : j < i := by omega
    let k : Fin (n^2) := ⟨j,hji.trans hi⟩
    rw [unique hp (show atID s.mem j (f k) from eq k)]
    exact h (show k < ⟨i,hi⟩ from hji)

def Stable (a z : Data) := ∀ j, j < 11 ∨ 17 < j ∧ j ≠ 23 ∧ j ≠ 30 → z.reg j = a.reg j

variable (P : Program) (tape : ℕ → Fin (radix P n)) (a : Data)
theorem comparePrev_ok {p q : Cell n} {i : ℕ}
    (h0 : a.reg 0 = n) (hc : a.reg 20 = 1+n^2+(i+1)) (ho : a.reg 25 = 1)
    (hflag : a.reg 30 ≠ 0) (hz : a.reg 31 = 0)
    (space : 1+n^2+(i+1) < radix P n)
    (hp : atID a.mem i p) (hq : atID a.mem (i+1) q) :
    ∃ t ≤ 17, ∃ z, Exec P X Y tape comparePrev a t z ∧
      z.mem = a.mem ∧ Stable a z ∧ (z.reg 30 ≠ 0 ↔ Good X Y a.mem (i+1)) := by
  let d := a.write (radix P n) 23 (a.reg 20 + radix P n - a.reg 25)
  have first : Exec P X Y tape (.bin 23 .sub 20 25) a 1 d := .prim _
  have dp : d.mem (d.reg 23) = (indexCell n p).val := by
    have dr : d.reg 23 = 1+n^2+i := by
      simp only [d,Data.write,hc,ho,if_true]
      rw [show 1+n^2+(i+1)+radix P n-1 = 1+n^2+i+radix P n by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [dr]
    exact hp
  have dq : d.mem (d.reg 20) = (indexCell n q).val := by
    change a.mem (a.reg 20) = _
    rw [hc]
    exact hq
  obtain ⟨b,cmp,mem,reg,_,_,_,test⟩ :=
    exec_compareAt P X Y (dropTape tape 1) d p q 23 20 (by decide) (by omega) h0 dp dq
  have bz : b.reg 31 = 0 := (reg _ (by decide)).trans hz
  have bf : b.reg 30 ≠ 0 := by rw [reg _ (by decide)]; exact hflag
  have kept : Stable a b := by
    intro j hj
    rw [reg _ (by omega)]
    exact if_neg (show j ≠ 23 by omega)
  rw [good_succ X Y hp hq,← test]
  by_cases ok : b.reg 17 ≤ b.reg 31
  · exact ⟨1+(12+(1+0)),by decide,b,.seq first (.seq cmp (.ifTrue ok .skip)),
      mem,kept,by omega⟩
  · refine ⟨1+(12+(1+1+1)),by decide,b.write (radix P n) 30 0,
      .seq first (.seq cmp (.ifFalse ok (.prim _))),mem,?_,?_⟩
    · intro j hj
      exact (show (b.write _ 30 0).reg j = b.reg j from if_neg (by omega)).trans (kept j hj)
    · simp [Data.write]; omega

theorem inspect_ok {i : ℕ}
    (h0 : a.reg 0 = n) (hc : a.reg 20 = 1+n^2+i) (ho : a.reg 25 = 1)
    (hf : a.reg 22 = 1+n^2) (hm : a.reg 24 = n^2)
    (hflag : a.reg 30 ≠ 0) (hz : a.reg 31 = 0)
    (space : 1+n^2+i < radix P n) (fit : ∀ k, a.mem k < radix P n)
    (valid : Before X Y a.mem i) :
    ∃ t ≤ 24, ∃ z, Exec P X Y tape inspect a t z ∧
      z.mem = a.mem ∧ Stable a z ∧ (z.reg 30 ≠ 0 ↔ Good X Y a.mem i) := by
  let d := a.write (radix P n) 11 (a.mem (a.reg 20))
  have load : Exec P X Y tape (.load 11 20) a 1 d := .prim _
  have d11 : d.reg 11 = a.mem (1+n^2+i) := by
    simp [d,Data.write,hc,Nat.mod_eq_of_lt (fit _)]
  have kept : Stable a d := by intro j hj; exact if_neg (show j ≠ 11 by omega)
  have d24 : d.reg 24 = n^2 := hm
  have d20 : d.reg 20 = 1+n^2+i := hc
  have d22 : d.reg 22 = 1+n^2 := hf
  by_cases bad : d.reg 24 ≤ d.reg 11
  · refine ⟨1+(1+1),by decide,d.write (radix P n) 30 0,.seq load (.ifTrue bad (.prim _)),
      rfl,?_,?_⟩
    · intro j hj
      exact (show (d.write _ 30 0).reg j = d.reg j from if_neg (by omega)).trans (kept j hj)
    · have no : ¬ Good X Y a.mem i := by
        rintro ⟨p,hp,_⟩
        unfold atID at hp
        have := (indexCell n p).isLt
        omega
      simp [Data.write,no]
  have lt : a.mem (1+n^2+i) < n^2 := by omega
  let q := (indexCell n).symm ⟨_,lt⟩
  have hq : atID a.mem i q := by
    simp [atID,q]
  cases i with
  | zero =>
    exact ⟨1+(1+(1+0)+1),by decide,d,.seq load (.ifFalse bad (.ifTrue (by omega) .skip)),
      rfl,kept,iff_of_true hflag ⟨q,hq,fun _ h => by omega⟩⟩
  | succ i =>
    obtain ⟨p,hp,_⟩ := valid i (by omega)
    obtain ⟨t,ht,z,step,mem,reg,ok⟩ := comparePrev_ok X Y P
      (dropTape (dropTape (dropTape tape 1) 1) 1) d (p:=p) (q:=q) (i:=i)
      h0 hc ho hflag hz space hp hq
    refine ⟨1+(1+(1+t+1)+1),by omega,z,.seq load (.ifFalse bad (.ifFalse (by omega) step)),
      mem,?_,ok⟩
    intro j hj
    exact (reg j hj).trans (kept j hj)

theorem body_ok {i : ℕ}
    (h0 : a.reg 0 = n) (hc : a.reg 20 = 1+n^2+i) (ho : a.reg 25 = 1)
    (hf : a.reg 22 = 1+n^2) (hm : a.reg 24 = n^2)
    (hflag : a.reg 30 ≠ 0 ↔ Before X Y a.mem i) (hz : a.reg 31 = 0)
    (space : 1+n^2+i < radix P n) (fit : ∀ k, a.mem k < radix P n) :
    ∃ t ≤ 26, ∃ z, Exec P X Y tape body a t z ∧
      z.mem = a.mem ∧ Stable a z ∧ (z.reg 30 ≠ 0 ↔ Before X Y a.mem (i+1)) := by
  rw [before_succ,← hflag]
  by_cases bad : a.reg 30 ≤ a.reg 31
  · have fail : a.reg 30 = 0 := by omega
    exact ⟨1+0,by decide,a,.ifTrue bad .skip,rfl,fun _ _ => rfl,by simp [fail]⟩
  have good : a.reg 30 ≠ 0 := by omega
  obtain ⟨t,ht,z,step,mem,reg,ok⟩ :=
    inspect_ok X Y P (dropTape tape 1) a h0 hc ho hf hm good hz space fit (hflag.mp good)
  exact ⟨1+t+1,by omega,z,.ifFalse bad step,mem,reg,by rw [ok,and_iff_right good]⟩

def Inv (s : Data) (i : ℕ) (a : Data) :=
  a.mem = s.mem ∧ a.reg 0 = n ∧ a.reg 22 = 1+n^2 ∧ a.reg 24 = n^2 ∧ a.reg 31 = 0 ∧
    (a.reg 30 ≠ 0 ↔ Before X Y s.mem i) ∧ (∀ j, 40 ≤ j → a.reg j = s.reg j)

set_option maxHeartbeats 500000 in
theorem init_ok (h0 : a.reg 0 = n) (space : 1+n^2+n^2 < radix P n) :
    ∃ z, Exec P X Y tape (straight initCode) a 7 z ∧
      z.reg 20 = 1+n^2 ∧ z.reg 21 = 1+n^2+n^2-1 ∧ z.reg 25 = 1 ∧ Inv X Y a 0 z := by
  have h1 : 1 < radix P n := by omega
  have h2 : n*n < radix P n := by rw [← sq]; omega
  have h3 : 1+n*n < radix P n := by rw [← sq]; omega
  have h4 : n*n+n*n < radix P n := by rw [← sq]; omega
  refine ⟨_,straight_exec P X Y initCode tape a,?_,?_,?_,rfl,h0,?_,?_,?_,?_,?_⟩
  · simp [initCode,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,sq]
  · simp [initCode,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h4,sq]; omega
  · exact Nat.mod_eq_of_lt h1
  · simp [initCode,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,sq]
  · simp [initCode,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt h2,sq]
  · exact Nat.zero_mod _
  · simp [initCode,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt h1,Before]
  · intro j hj
    simp [initCode,calculate,Prim.eval,Data.write,show j ≠ 25 by omega,show j ≠ 31 by omega,
      show j ≠ 30 by omega,show j ≠ 24 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,
      show j ≠ 22 by omega]

end Validate
open Validate
/-- A linear, deterministic acceptance test for the RAM's candidate list.
The input memory contains machine words, with no required scratch values. -/
theorem checkCells_spec (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (hn : 0 < n) (hf : 15 ≤ P.factor)
    (h0 : s.reg 0 = n) (hmem : ∀ i, s.mem i < radix P n) :
    ∃ t ≤ 100*n^2, ∃ z, Exec P X Y tape checkCells s t z ∧
      z.mem = s.mem ∧ z.reg 0 = n ∧ (z.reg 30 ≠ 0 ↔ StrictReady X Y s) ∧
      (∀ j, 40 ≤ j → z.reg j = s.reg j) := by
  have pos : 0 < n^2 := by positivity
  have space : 1+n^2+n^2 < radix P n := calc
    _ ≤ (n+1)^3 := by nlinarith [Nat.zero_le (n^3)]
    _ ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ < _ := radix_lower _ _
  obtain ⟨u,init,start,stop,unit,hi⟩ := init_ok X Y P tape s h0 space
  obtain ⟨t,z,loop,_,ht,_,_,_,post⟩ := exec_range_bounds (cur:=20) (last:=21) (one:=25)
    (base:=1+n^2) (m:=n^2) P X Y (dropTape tape 7) u body (Inv X Y s)
    (fun _ => 0) (fun _ => 26) (by decide) (by decide) (by omega)
    space start stop unit hi (by
      intro i hi a w cur last one ha
      obtain ⟨ma,a0,a22,a24,a31,fl,st⟩ := ha
      obtain ⟨t,ht,b,step,mb,reg,ok⟩ :=
        body_ok X Y P w a a0 cur one a22 a24 (by rwa [ma]) a31 (by omega) (by rwa [ma])
      rw [ma] at ok
      refine ⟨t,b,step,Nat.zero_le _,ht,(reg _ (by decide)).trans cur,
        (reg _ (by decide)).trans last,(reg _ (by decide)).trans one,mb.trans ma,
        (reg 0 (by decide)).trans a0,(reg 22 (by decide)).trans a22,
        (reg 24 (by decide)).trans a24,(reg 31 (by decide)).trans a31,ok,?_⟩
      intro j hj
      exact (show (b.write _ 20 _).reg j = b.reg j from if_neg (by omega)).trans
        ((reg j (by omega)).trans (st j hj)))
  rw [rangeCost_const] at ht
  obtain ⟨mem,z0,_,_,_,flag,stable⟩ := post
  exact ⟨7+t,by omega,z,.seq init loop,mem,z0,flag.trans (before_all X Y s),stable⟩

end XYSort.RAM
end

-- Solutions.LabelSort
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
theorem sample_size_bound (x : Cell n → Fin d) : sampleSize x ≤ n^2 := by
  simpa [sampleSize,Cell,Fintype.card_prod,pow_two] using
    card_le_univ (univ.filter fun p => x p = 0)

theorem strict_of_sorted (X Y : Fin n → ℝ) (s : Data) (xs : List (Cell n))
    (arr : MS.Arr s (1+n^2) xs) (len : xs.length = n^2) (nd : xs.Nodup)
    (sort : MS.Sorted X Y xs) : StrictReady X Y s := by
  have strict : xs.Pairwise (fun a b => trueRank X Y a < trueRank X Y b) := by
    unfold MS.Sorted at sort
    apply (sort.and nd).imp
    intro a b h
    exact lt_of_le_of_ne h.1 ((trueRank_inj X Y).ne h.2)
  let f := fun i : Fin (n^2) => xs.get (Fin.cast len.symm i)
  refine ⟨f,?_,?_⟩
  · intro i j h
    exact List.pairwise_iff_get.mp strict _ _ ((Fin.cast_lt_cast len.symm).mpr h)
  · intro i
    exact arr i.val (Fin.cast len.symm i).isLt

set_option maxHeartbeats 1000000 in
theorem exec_sortLabels (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (x : Cell n → Fin d) (M : ℕ)
    (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) (h32 : s.reg 32 = sampleSize x+1)
    (mem : ∀ p, s.mem (1+3*n^2+(indexCell n p).val) = sampleRank x (trueRank X Y) p)
    (small : ∀ i, (bucket x (trueRank X Y) i).card ≤ M) :
    ∃ t ≤ 2000*n^2*(Nat.log 2 (M+1)+1), ∃ z,
      Exec P X Y tape sortLabels s t z ∧ StrictReady X Y z := by
  let K := sampleSize x + 1
  have hm := sample_size_bound x
  have hk : K ≤ n^2+1 := by unfold K; omega
  have pos : 0 < K := Nat.succ_pos _
  have space : 1+6*n^2 < radix P n := lt_of_le_of_lt (Nat.le_add_right _ _) (Count.radixSetup_space P hn hf).1
  have sq : 4 ≤ n^2 := by nlinarith
  obtain ⟨i,ic,u,xs,setupRun,base,regs,arr,len,nd,retain⟩ :=
    setup_correct P X Y tape s K hn hf h0 h32 pos hk
  let rank := trueRank X Y
  let k := fun i => u.mem (1+3*n^2+i)
  have key : ∀ p, k (indexCell n p).val = sampleRank x rank p :=
    fun p => (retain _).trans (mem p)
  have hl : (ids xs).length = n^2 := (ids_length xs).trans len
  have bounded : ∀ v ∈ ids xs, 1+3*n^2+v < radix P n ∧ k v < radix P n ∧
      (1+3*n^2+v < 1+4*n^2 ∨ 1+4*n^2+K ≤ 1+3*n^2+v) ∧
      (1+3*n^2+v < 1+n^2 ∨ 1+n^2+(ids xs).length ≤ 1+3*n^2+v) := by
    intro v hv
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
    have idlt := (indexCell n p).isLt
    have le := sampleRank_le_size x rank p
    rw [key]
    omega
  have rs : Count.Regs u (1+2*n^2) (1+4*n^2) (ids xs).length K (1+3*n^2) 1 (1+n^2) := by
    rw [hl]; exact regs
  obtain ⟨j,jc,v,pass,kept,_,out,tab⟩ := Count.digit_ends_correct P X Y (dropTape tape i) u
    (1+2*n^2) (1+4*n^2) K (1+3*n^2) 1 (1+n^2) k (ids xs)
    (by omega) (by omega) (by omega) pos (by decide) (by omega)
    (by unfold MS.Apart; omega) (by unfold MS.Apart; omega) (by unfold MS.Apart; omega)
    bounded base rs ((at_iff _ _ _).mpr arr) (fun _ _ => rfl)
  let ls := parts x rank xs
  obtain ⟨perm,short,ordered⟩ := parts_spec x rank xs (trueRank_inj X Y) nd small
  have lm : ls.length = K := parts_length x rank xs
  have ln : ls.flatten.length = n^2 := perm.length_eq.trans len
  unfold K at out
  rw [bins_eq x rank xs k key] at out
  have ends : MS.Ends v (1+4*n^2) (1+n^2) ls := by
    intro l hl'
    rw [lm] at hl'
    rw [tab _ hl']
    dsimp only [K]
    rw [prefix_eq x rank xs k key l hl']
  have vb : MS.Base n v := ⟨(kept _ (by decide)).trans base.1,
    (kept _ (by decide)).trans base.2.1,(kept _ (by decide)).trans base.2.2⟩
  have vr : v.reg 28 = 1+n^2 ∧ v.reg 22 = 1+2*n^2 ∧ v.reg 23 = 1+4*n^2 ∧
      v.reg 25 = ls.length := by
    rw [lm,kept 28 (by decide),kept 22 (by decide),kept 23 (by decide),kept 25 (by decide)]
    exact ⟨regs.2.2.2.2.2.2,regs.1,regs.2.1,regs.2.2.2.1⟩
  obtain ⟨l,lc,z,ys,sort,za,py,sy⟩ := MS.sort_parts P X Y (dropTape (dropTape tape i) j) v
    ls (1+n^2) (1+2*n^2) (1+4*n^2) (M+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold MS.Apart; omega)
    (by unfold MS.Apart; omega) (by unfold MS.Apart; omega) vb vr
    ((at_iff _ _ _).mp out) ends short ordered
  refine ⟨i+(j+l),?_,z,.seq setupRun (.seq pass sort),
    strict_of_sorted X Y z ys za (py.length_eq.trans ln) ((py.trans perm).nodup_iff.mpr nd) sy⟩
  have big := Nat.mul_le_mul_right (Nat.log 2 (M+1)+1)
    (show 300*(ls.flatten.length+ls.length+1) ≤ 900*n^2 by omega)
  have lower : n^2 ≤ n^2*(Nat.log 2 (M+1)+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.mul_assoc 900] at big
  rw [Nat.mul_assoc 2000]
  omega

end XYSort.RAM.Label
end

-- Solutions.ProbeSpec
section
namespace XYSort.RAM.Locate
open Bucket
variable {n d : ℕ} [NeZero d]
def Const (n b m p : ℕ) (s : Data) :=
  MS.Base n s ∧ s.reg 2 = b ∧ s.reg 3 = m ∧ s.reg 12 = p

def Kept (s z : Data) :=
  z.mem = s.mem ∧ ∀ j, j < 4 ∨ j = 9 ∨ j = 12 ∨ 17 < j → z.reg j = s.reg j

theorem Kept.trans {s u z : Data} (h : Kept s u) (g : Kept u z) : Kept s z :=
  ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

theorem Kept.fix {s z : Data} {n b m p : ℕ} (h : Kept s z) (c : Const n b m p s) :
    Const n b m p z := by
  unfold Const MS.Base
  rw [h.2 0 (by decide),h.2 1 (by decide),h.2 9 (by decide),h.2 2 (by decide),
    h.2 3 (by decide),h.2 12 (by decide)]
  exact c

theorem Kept.samp {s z : Data} {X Y : Fin n → ℝ} {x : Cell n → Fin d} {b : ℕ}
    (h : Kept s z) (c : Sample X Y x s b) : Sample X Y x z b := by
  intro i
  rw [h.1,c]

def ProbeSpec (cmd : Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (p : Cell n) (s : Data) (b lo hi j : ℕ),
    n^2 ≤ radix P n → b+sampleSize x < radix P n →
    Const n b (sampleSize x) (indexCell n p).val s → Sample X Y x s b →
    s.reg 4 = lo → s.reg 5 = hi → s.reg 6 = j →
    lo ≤ j → j < hi → hi ≤ sampleSize x →
    let r := sampleRank x (trueRank X Y) p
    ∃ t ≤ 25, ∃ z, Exec P X Y tape cmd s t z ∧ Kept s z ∧
      z.reg 4 = (if j < r then j+1 else lo) ∧ z.reg 5 = (if j < r then hi else j)

def TightSpec (cmd : Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (p : Cell n) (s : Data) (b lo hi j : ℕ),
    n^2 ≤ radix P n → b+sampleSize x < radix P n →
    Const n b (sampleSize x) (indexCell n p).val s → Sample X Y x s b →
    s.reg 4 = lo → s.reg 5 = hi → s.reg 6 = j →
    let r := sampleRank x (trueRank X Y) p
    lo ≤ r → r ≤ hi → hi ≤ sampleSize x →
    ∃ t ≤ 35, ∃ z, Exec P X Y tape cmd s t z ∧ Kept s z ∧
      lo ≤ z.reg 4 ∧ z.reg 4 ≤ r ∧ r ≤ z.reg 5 ∧ z.reg 5 ≤ hi ∧
      (j < r → j < z.reg 4) ∧ (r ≤ j → z.reg 5 ≤ j)

def BinarySpec (cmd : Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (p : Cell n) (s : Data) (b lo hi : ℕ),
    n^2 ≤ radix P n → b+sampleSize x < radix P n → 2*sampleSize x+2 < radix P n →
    Const n b (sampleSize x) (indexCell n p).val s → Sample X Y x s b →
    s.reg 4 = lo → s.reg 5 = hi →
    let r := sampleRank x (trueRank X Y) p
    lo ≤ r → r ≤ hi → hi ≤ sampleSize x →
    ∃ t ≤ 50*(Nat.clog 2 (hi-lo+1)+1), ∃ z, Exec P X Y tape cmd s t z ∧ Kept s z ∧ z.reg 4 = r

def ManySpec (cmd : ℕ → Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (p : Cell n) (s : Data) (b a lo hi : ℕ) (js : List ℕ),
    n^2 ≤ radix P n → b+sampleSize x < radix P n → a+js.length < radix P n →
    Const n b (sampleSize x) (indexCell n p).val s → Sample X Y x s b →
    s.reg 4 = lo → s.reg 5 = hi → s.reg 18 = a → Probes s a js →
    let r := sampleRank x (trueRank X Y) p
    lo ≤ r → r ≤ hi → hi ≤ sampleSize x →
    ∃ t ≤ 40*js.length, ∃ z, Exec P X Y tape (cmd js.length) s t z ∧
      z.mem = s.mem ∧ (∀ j, j < 4 ∨ j = 9 ∨ j = 12 ∨ 18 < j → z.reg j = s.reg j) ∧
      z.reg 18 = a+js.length ∧ lo ≤ z.reg 4 ∧ z.reg 4 ≤ r ∧ r ≤ z.reg 5 ∧ z.reg 5 ≤ hi ∧
      ∀ j ∈ js, (j < r → j < z.reg 4) ∧ (r ≤ j → z.reg 5 ≤ j)

end XYSort.RAM.Locate
end

-- Solutions.Probe
section
namespace XYSort.RAM.Locate
open Bucket
/-- Update the lower bound to j+1 on a strict predecessor and the upper
bound to j otherwise. Neither branch changes any memory. -/
theorem probe_correct : ProbeSpec probe := by
  intro n d _ P X Y tape x p s b lo hi j space fit const sample low high idx _ lt lim r
  let i : Fin (sampleSize x) := ⟨j,lt.trans_le lim⟩
  let q := sampleEntry x (trueRank X Y) (trueRank_inj X Y) i
  have before : trueRank X Y q < trueRank X Y p ↔ j < r := by
    obtain ⟨sampled,rank⟩ := sampleEntry_spec x (trueRank X Y) (trueRank_inj X Y) i
    unfold q
    rw [sample_before_iff sampled,rank]
  let u := s.write (radix P n) 11 (s.reg 2+s.reg 6)
  let v := u.write (radix P n) 11 (u.mem (u.reg 11))
  have addr : Exec P X Y tape (.bin 11 .add 2 6) s 1 u := .prim _
  have read : Exec P X Y (dropTape tape 1) (.load 11 11) u 1 v := .prim _
  have h11 : v.reg 11 = (indexCell n q).val := by
    change s.mem ((s.reg 2+s.reg 6) % radix P n) % radix P n = _
    rw [const.2.1,idx,Nat.mod_eq_of_lt (by omega : b+j < radix P n)]
    have cell : s.mem (b+j) = (indexCell n q).val := sample i
    rw [cell,Nat.mod_eq_of_lt ((indexCell n q).isLt.trans_le space)]
  obtain ⟨w,compare,mem,regs,flag⟩ :=
    exec_compareCells P X Y (dropTape (dropTape tape 1) 1) v q p const.1.1 h11 const.2.2.2
  have keep (a : ℕ) (ha : a < 11 ∨ a = 12 ∨ 17 < a) : w.reg a = s.reg a := by
    rw [regs a (by omega)]
    simp [v,u,Data.write,show a ≠ 11 by omega]
  rw [if_congr before rfl rfl] at flag
  have zero := (keep 9 (by decide)).trans const.1.2.2
  have index := (keep 6 (by decide)).trans idx
  by_cases hj : j < r
  · rw [if_pos hj] at flag
    let z := w.write (radix P n) 4 (w.reg 6+w.reg 1)
    refine ⟨14,by decide,z,.seq addr (.seq read (.seq compare (.ifTrue (by omega) (.prim _)))),
      ⟨mem,?_⟩,?_,?_⟩
    · intro a ha
      exact (show z.reg a = w.reg a from if_neg (by omega)).trans (keep a (by omega))
    · change (w.reg 6+w.reg 1) % radix P n = _
      rw [index,keep 1 (by decide),const.1.2.1,Nat.mod_eq_of_lt (by omega),if_pos hj]
    · rw [if_pos hj]
      exact (keep 5 (by decide)).trans high
  · rw [if_neg hj] at flag
    let z := w.write (radix P n) 5 (w.reg 6+w.reg 9)
    refine ⟨15,by decide,z,.seq addr (.seq read (.seq compare (.ifFalse (by omega) (.prim _)))),
      ⟨mem,?_⟩,?_,?_⟩
    · intro a ha
      exact (show z.reg a = w.reg a from if_neg (by omega)).trans (keep a (by omega))
    · rw [if_neg hj]
      exact (keep 4 (by decide)).trans low
    · change (w.reg 6+w.reg 9) % radix P n = _
      rw [index,zero,add_zero,Nat.mod_eq_of_lt (by omega),if_neg hj]

end XYSort.RAM.Locate
end

-- Solutions.ManyProbes
section
namespace XYSort.RAM.Locate
theorem tight_correct {pr : Cmd} (h : ProbeSpec pr) : TightSpec (tight pr) := by
  intro n d _ P X Y tape x p s b lo hi j space fit c sm h4 h5 h6 r low high bound
  have same : Kept s s := ⟨rfl,fun _ _ => rfl⟩
  by_cases upper : hi ≤ j
  · exact ⟨1,by decide,s,.ifTrue (by omega) .skip,same,by omega⟩
  by_cases lower : lo ≤ j
  · obtain ⟨t,ht,z,run,keep,z4,z5⟩ := h P X Y (dropTape (dropTape tape 1) 1)
      x p s b lo hi j space fit c sm h4 h5 h6 lower (by omega) bound
    refine ⟨1+(1+t)+1,by omega,z,.ifFalse (by omega) (.ifTrue (by omega) run),keep,?_⟩
    rw [z4,z5]
    split <;> omega
  · exact ⟨4,by decide,s,.ifFalse (by omega) (.ifFalse (by omega) .skip),same,by omega⟩

private theorem fetch_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {a j : ℕ}
    (one : s.reg 1 = 1) (ptr : s.reg 18 = a) (word : s.mem a = j)
    (space : a+1 < radix P n) :
    ∃ z, Exec P X Y tape fetch s 2 z ∧ z.mem = s.mem ∧
      (∀ i, i ≠ 6 → i ≠ 18 → z.reg i = s.reg i) ∧
      z.reg 6 = j % radix P n ∧ z.reg 18 = a+1 := by
  let u := s.write (radix P n) 6 (s.mem (s.reg 18))
  let z := u.write (radix P n) 18 (u.reg 18 + u.reg 1)
  have load : Exec P X Y tape (.load 6 18) s 1 u := .prim _
  have inc : Exec P X Y (dropTape tape 1) (.bin 18 .add 18 1) u 1 z := .prim _
  refine ⟨z,.seq load inc,rfl,?_,?_,?_⟩
  · intro i h6 h18
    simp [z,u,Data.write,h6,h18]
  · simp [z,u,Data.write,ptr,word]
  · simp [z,u,Data.write,ptr,one,Nat.mod_eq_of_lt space]

theorem many_correct {cmd : Cmd} (h : TightSpec cmd) : ManySpec (many cmd) := by
  intro n d _ P X Y tape x p s b a lo hi js
  induction js generalizing s a lo hi tape with
  | nil =>
    intro _ _ _ _ _ h4 h5 h18 _ r low high _
    exact ⟨0,le_rfl,s,.skip,rfl,fun _ _ => rfl,h18,by omega,by omega,by omega,by omega,
      fun j hj => (List.not_mem_nil hj).elim⟩
  | cons j js ih =>
    intro space fit endFit c sm h4 h5 h18 words r low high bound
    rw [List.length_cons] at endFit
    have word : s.mem a = j := words 0 (by simp)
    obtain ⟨u,read,um,us,u6,u18⟩ := fetch_correct P X Y tape s c.1.2.1 h18 word (by omega)
    have uc : Const n b (sampleSize x) (indexCell n p).val u := by
      unfold Const MS.Base
      rw [us 0 (by decide) (by decide),us 1 (by decide) (by decide),
        us 9 (by decide) (by decide),us 2 (by decide) (by decide),
        us 3 (by decide) (by decide),us 12 (by decide) (by decide)]
      exact c
    have sample : Sample X Y x u b := by intro i; rw [um,sm]
    obtain ⟨t,ht,v,step,keep,vlo,v4,v5,vhi,left,right⟩ :=
      h P X Y (dropTape tape 2) x p u b lo hi (j % radix P n) space fit uc sample
        ((us 4 (by decide) (by decide)).trans h4)
        ((us 5 (by decide) (by decide)).trans h5) u6 low high bound
    have next : Probes v (a+1) js := by
      intro i hi
      rw [keep.1,um,show a+1+i = a+(i+1) by omega,words (i+1) (by simpa using hi)]
      rfl
    obtain ⟨t',ht',z,loop,zm,zs,z18,zlo,z4,z5,zhi,all⟩ :=
      ih (dropTape (dropTape tape 2) t) v (a+1) (v.reg 4) (v.reg 5)
        space fit (by omega) (keep.fix uc) (keep.samp sample) rfl rfl
        ((keep.2 18 (by decide)).trans u18) next v4 v5 (vhi.trans bound)
    refine ⟨2+(t+t'),by rw [List.length_cons]; omega,z,.seq read (.seq step loop),
      zm.trans (keep.1.trans um),?_,?_,vlo.trans zlo,z4,z5,zhi.trans vhi,?_⟩
    · intro i hi
      exact (zs i hi).trans ((keep.2 i (by omega)).trans (us i (by omega) (by omega)))
    · rw [List.length_cons]
      omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · by_cases lt : k < radix P n
        · rw [Nat.mod_eq_of_lt lt] at left right
          exact ⟨fun e => (left e).trans_le zlo,fun e => zhi.trans (right e)⟩
        · exact ⟨by omega,by omega⟩
      · exact all k tail

end XYSort.RAM.Locate
end

-- Solutions.BinaryLocate
section
namespace XYSort.RAM.Locate
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem exec_binaryGuard (one : s.reg 1 = 1) (fit : s.reg 4+1 < radix P n) :
    ∃ z, Exec P X Y tape binaryGuard s 1 z ∧ Kept s z ∧ z.reg 4 = s.reg 4 ∧
      z.reg 5 = s.reg 5 ∧ z.reg 7 = s.reg 4+1 := by
  refine ⟨_,.prim (.bin 7 .add 4 1),⟨rfl,?_⟩,rfl,rfl,?_⟩
  · intro j hj
    exact if_neg (by omega)
  · change (s.reg 4+s.reg 1) % radix P n = _
    rw [one,Nat.mod_eq_of_lt fit]

private theorem exec_midpoint {lo hi : ℕ} (r4 : s.reg 4 = lo) (r5 : s.reg 5 = hi)
    (fit : lo+hi < radix P n) (two : 2 < radix P n) :
    ∃ z, Exec P X Y tape (straight midpointCode) s 3 z ∧ Kept s z ∧
      z.reg 4 = lo ∧ z.reg 5 = hi ∧ z.reg 6 = (lo+hi)/2 := by
  have half : (lo+hi)/2 < radix P n := by omega
  refine ⟨_,straight_exec P X Y midpointCode tape s,⟨rfl,?_⟩,r4,r5,?_⟩
  · intro j hj
    simp only [midpointCode,calculate,Prim.eval,Data.write,show j ≠ 6 by omega,
      show j ≠ 7 by omega,if_false]
  · simp (config := {decide := true}) only [midpointCode,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,r4,r5,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt two,
      Nat.mod_eq_of_lt half]

theorem binary_correct {pr : Cmd} (h : ProbeSpec pr) : BinarySpec (binaryCmd pr) := by
  intro n d inst P X Y tape x p s b lo hi space fit room c sample r4 r5 r left right top
  have loop (fuel : ℕ) (w : ℕ → Fin (radix P n)) (u : Data) (low high : ℕ)
      (cu : Const n b (sampleSize x) (indexCell n p).val u) (su : Sample X Y x u b)
      (u4 : u.reg 4 = low) (u5 : u.reg 5 = high) (u7 : u.reg 7 = low+1)
      (hl : low ≤ r) (hr : r ≤ high) (hu : high ≤ sampleSize x)
      (width : high-low+1 ≤ 2^fuel) :
      ∃ t ≤ 31*fuel+2, ∃ z, Exec P X Y w (binaryLoop pr) u t z ∧ Kept u z ∧ z.reg 4 = r := by
    induction fuel generalizing w u low high with
    | zero =>
      rw [pow_zero] at width
      exact ⟨2,by omega,u,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩
    | succ fuel ih =>
      by_cases more : low < high
      · rw [pow_succ] at width
        obtain ⟨a,mid,ak,a4,a5,a6⟩ :=
          exec_midpoint P X Y (dropTape w 1) u u4 u5 (by omega) (by omega)
        let w' := dropTape (dropTape w 1) 3
        obtain ⟨i,ic,v,probe,vk,v4,v5⟩ :=
          h P X Y w' x p a b low high ((low+high)/2) space fit
            (ak.fix cu) (ak.samp su) a4 a5 a6 (by omega) (by omega) hu
        have sub : v.reg 4 ≤ r ∧ r ≤ v.reg 5 ∧ v.reg 5 ≤ high ∧
            v.reg 5-v.reg 4+1 ≤ 2^fuel := by
          rw [v4,v5]
          split <;> omega
        obtain ⟨le1,le2,le3,len⟩ := sub
        have keep := ak.trans vk
        obtain ⟨d',guardRun,dk,d4,d5,d7⟩ :=
          exec_binaryGuard P X Y (dropTape w' i) v (keep.fix cu).1.2.1 (by omega)
        have full := keep.trans dk
        obtain ⟨j,jc,z,run,zk,done⟩ :=
          ih (dropTape w (1+(3+(i+1))+1)) d' (v.reg 4) (v.reg 5)
            (full.fix cu) (full.samp su) d4 d5 d7 le1 le2 (le3.trans hu) len
        exact ⟨1+(3+(i+1))+1+j,by omega,z,
          .whileTrue (by omega) (.seq mid (.seq probe guardRun)) run,full.trans zk,done⟩
      · exact ⟨2,by omega,u,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩
  obtain ⟨u,guardRun,uk,u4,u5,u7⟩ := exec_binaryGuard P X Y tape s c.1.2.1 (by omega)
  obtain ⟨t,tc,z,run,zk,done⟩ :=
    loop (Nat.clog 2 (hi-lo+1)) (dropTape tape 1) u lo hi (uk.fix c) (uk.samp sample)
      (u4.trans r4) (u5.trans r5) (by omega) left right top (Nat.le_pow_clog (by decide) _)
  exact ⟨1+t,by omega,z,.seq guardRun run,uk.trans zk,done⟩

end XYSort.RAM.Locate
end

-- Solutions.OneLocateSpec
section
namespace XYSort.RAM.Locate
def fee (m k : ℕ) (bad : Prop) [Decidable bad] :=
  1400 + 50*Nat.clog 2 (2*k+1) + if bad then 50*Nat.clog 2 (m+1) else 0

def OneSpec (cmd : Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (p : Cell n) (s : Data) (b a k : ℕ) (E : Finset (Cell n)) (js : List ℕ),
    n^2 ≤ radix P n → b+sampleSize x < radix P n → a+32 < radix P n →
    2*sampleSize x+2 < radix P n →
    Const n b (sampleSize x) (indexCell n p).val s → Sample X Y x s b →
    s.reg 18 = a → Probes s a js → js.length = 32 → (∀ j ∈ js, j < radix P n) →
    let r := sampleRank x (trueRank X Y) p
    (p ∉ E → Bracket js r k) →
    ∃ t ≤ fee (sampleSize x) k (p ∈ E), ∃ z, Exec P X Y tape cmd s t z ∧
      z.mem = s.mem ∧ (∀ j, j < 4 ∨ j = 9 ∨ j = 12 ∨ 18 < j → z.reg j = s.reg j) ∧
      z.reg 18 = a+32 ∧ z.reg 4 = r

def AllSpec (cmd : Cmd) : Prop :=
  ∀ {n d : ℕ} [NeZero d] (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (x : Cell n → Fin d) (s : Data) (b a c k : ℕ) (E : Finset (Cell n)) (js : Cell n → List ℕ),
    0 < n → n^2 ≤ radix P n → b+sampleSize x < radix P n → a+32*n^2 < radix P n →
    c+n^2 < radix P n → 2*sampleSize x+2 < radix P n →
    c+n^2 ≤ b → c+n^2 ≤ a →
    MS.Base n s → s.reg 2 = b → s.reg 3 = sampleSize x → s.reg 12 = 0 →
    s.reg 18 = a → s.reg 19 = c → s.reg 20 = n^2 →
    Sample X Y x s b → (∀ p, Probes s (a + 32*(indexCell n p).val) (js p)) →
    (∀ p, (js p).length = 32) → (∀ p, ∀ j ∈ js p, j < radix P n) →
    (∀ p ∉ E, Bracket (js p) (sampleRank x (trueRank X Y) p) k) →
    ∃ t ≤ 20*(n^2+1) + ∑ p : Cell n, fee (sampleSize x) k (p ∈ E), ∃ z,
      Exec P X Y tape cmd s t z ∧ MS.Base n z ∧ z.reg 3 = sampleSize x ∧
      ∀ p, z.mem (c+(indexCell n p).val) = sampleRank x (trueRank X Y) p

end XYSort.RAM.Locate
end

-- Solutions.OneLocate
section
namespace XYSort.RAM.Locate
/-- The lower endpoint may already be near zero, even when no probe
strictly precedes the target. -/
theorem Bracket.width {js : List ℕ} {r k lo hi : ℕ} (h : Bracket js r k)
    (probed : ∀ j ∈ js, (j < r → j < lo) ∧ (r ≤ j → hi ≤ j)) :
    hi - lo ≤ 2*k := by
  obtain ⟨left,j,hj,rj,jk⟩ := h
  have top := (probed j hj).2 rj
  rcases left with low | ⟨i,hi,ir,ik⟩
  · omega
  · have bot := (probed i hi).1 ir
    omega

theorem one_correct {many : ℕ → Cmd} {bin : Cmd} (a : ManySpec many) (b : BinarySpec bin) :
    OneSpec (oneCmd many bin) := by
  intro n d inst P X Y tape x p s base addr k E js space fit room size c samp s18
    probes len _ r good
  let u := calculate P X Y tape s oneInit
  have init : Exec P X Y tape (straight oneInit) s 2 u := straight_exec P X Y oneInit tape s
  have keep : Kept s u := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [u,oneInit,calculate,Prim.eval,Data.write,show j ≠ 4 by omega,show j ≠ 5 by omega]
  have u4 : u.reg 4 = 0 := Nat.zero_mod _
  have u5 : u.reg 5 = sampleSize x := by
    change (s.reg 3+s.reg 9) % radix P n = _
    rw [c.2.2.1,c.1.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  let w := dropTape tape 2
  obtain ⟨i,ic,v,first,mem,reg,v18,_,left,right,top,seen⟩ :=
    a P X Y w x p u base addr 0 (sampleSize x) js space fit (by omega)
      (keep.fix c) (keep.samp samp) u4 u5 s18 probes (Nat.zero_le _)
      (sampleRank_le_size _ _ _) le_rfl
  rw [len] at first ic v18
  have cv : Const n base (sampleSize x) (indexCell n p).val v := by
    unfold Const MS.Base
    rw [reg 0 (by decide),reg 1 (by decide),reg 9 (by decide),reg 2 (by decide),
      reg 3 (by decide),reg 12 (by decide)]
    exact keep.fix c
  have sv : Sample X Y x v base := by
    intro j
    rw [mem]
    exact keep.samp samp j
  obtain ⟨j,jc,z,last,zk,done⟩ := b P X Y (dropTape w i) x p v base (v.reg 4) (v.reg 5)
    space fit size cv sv rfl rfl left right top
  refine ⟨2+(i+j),?_,z,.seq init (.seq first last),zk.1.trans (mem.trans keep.1),?_,
    (zk.2 18 (by decide)).trans v18,done⟩
  · unfold fee
    by_cases bad : p ∈ E
    · rw [if_pos bad]
      have := Nat.clog_mono_right (b := 2)
        (show v.reg 5 - v.reg 4 + 1 ≤ sampleSize x + 1 by omega)
      omega
    · rw [if_neg bad]
      have := Nat.clog_mono_right (b := 2) (Nat.add_le_add_right ((good bad).width seen) 1)
      omega
  · intro m hm
    exact (zk.2 m (by omega)).trans ((reg m hm).trans (keep.2 m (by omega)))

end XYSort.RAM.Locate
end

-- Solutions.AllLocate
section
namespace XYSort.RAM.Locate
theorem all_correct {one : Cmd} (h : OneSpec one) : AllSpec (allCmd one) := by
  intro n d inst P X Y tape x s b a c k E js hn hn' hb ha hc hm cb ca
    base r2 r3 r12 r18 r19 r20 sample probes len fits brackets
  let cost (i : ℕ) := if hi : i < n^2 then
      fee (sampleSize x) k ((indexCell n).symm ⟨i,hi⟩ ∈ E) else 0
  have total : ∑ i ∈ Finset.range (n^2), cost i =
      ∑ p : Cell n, fee (sampleSize x) k (p ∈ E) := by
    rw [← Fin.sum_univ_eq_sum_range cost, ← Equiv.sum_comp (indexCell n).symm
      (fun p => fee (sampleSize x) k (p ∈ E))]
    exact Finset.sum_congr rfl fun i _ => by simp [cost,i.isLt]
  let I (i : ℕ) (u : Data) := Const n b (sampleSize x) i u ∧
    u.reg 18 = a + 32*i ∧ u.reg 19 = c ∧
    (∀ j, c+n^2 ≤ j → u.mem j = s.mem j) ∧
    ∀ p, (indexCell n p).val < i →
      u.mem (c+(indexCell n p).val) = sampleRank x (trueRank X Y) p
  have pos : 0 < n^2 := pow_pos hn _
  have dec : (n^2+radix P n-1) % radix P n = n^2-1 := by
    rw [show n^2+radix P n-1 = radix P n+(n^2-1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let v := s.write (radix P n) 20 (s.reg 20+radix P n-s.reg 1)
  have init : I 0 v :=
    ⟨⟨base,r2,r3,r12⟩,by simpa [v,Data.write] using r18,r19,fun _ _ => rfl,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have stop : v.reg 20 = 0+n^2-1 := by
    simp [v,Data.write,r20,base.2.1,dec]
  let body := Cmd.seq one (.seq (.bin 5 .add 19 12) (.store 5 4))
  have step (i : ℕ) (hi : i < n^2) (u : Data) (w : ℕ → Fin (radix P n))
      (u12 : u.reg 12 = 0+i) (u20 : u.reg 20 = 0+n^2-1) (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ t z, Exec P X Y w body u t z ∧ 0 ≤ t ∧ t ≤ cost i + 2 ∧
        z.reg 12 = 0+i ∧ z.reg 20 = 0+n^2-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 12 (0+i+1)) := by
    obtain ⟨cu,u18,u19,frame,prev⟩ := inv
    let p := (indexCell n).symm ⟨i,hi⟩
    have ip : (indexCell n p).val = i := by simp [p]
    have up : Probes u (a+32*i) (js p) := by
      intro j hj
      have hj' := probes p j hj
      rw [ip] at hj'
      exact (frame _ (by omega)).trans hj'
    have us : Sample X Y x u b := fun j => (frame _ (by omega)).trans (sample j)
    obtain ⟨t,ht,y,ex,mem,keep,y18,y4⟩ := h P X Y w x p u b (a+32*i) k E (js p)
      hn' hb (by omega) hm (by rw [ip]; exact cu) us u18 up (len p) (fits p) (brackets p)
    have y12 := (keep 12 (by decide)).trans u12
    have y19 := (keep 19 (by decide)).trans u19
    let z := (y.write (radix P n) 5 (y.reg 19 + y.reg 12)).store 5 4
    have run : Exec P X Y w body u (t+2) z :=
      .seq ex (.seq (.prim (.bin 5 .add 19 12)) (.prim (.store 5 4)))
    have save (j : ℕ) : z.mem j =
        if j = c+i then sampleRank x (trueRank X Y) p else u.mem j := by
      simp (config := {decide := true}) only [z,Data.store,Data.write,if_true,if_false,
        y12,y19,y4,mem,Nat.zero_add,Nat.mod_eq_of_lt (show c+i < radix P n by omega)]
    refine ⟨_,z,run,Nat.zero_le _,?_,
      y12,(keep 20 (by decide)).trans u20,(keep 1 (by decide)).trans u1,
      ⟨⟨(keep 0 (by decide)).trans cu.1.1,(keep 1 (by decide)).trans u1,
          (keep 9 (by decide)).trans cu.1.2.2⟩,(keep 2 (by decide)).trans cu.2.1,
        (keep 3 (by decide)).trans cu.2.2.1,?_⟩,?_,y19,?_,?_⟩
    · exact Nat.add_le_add (by simpa only [cost,dif_pos hi] using ht) le_rfl
    · simp [Data.write,Nat.mod_eq_of_lt (show i+1 < radix P n by omega)]
    · change y.reg 18 = _
      omega
    · intro j hj
      change z.mem j = _
      rw [save,if_neg (by omega),frame j hj]
    · intro q hq
      change z.mem (c+(indexCell n q).val) = _
      rw [save]
      by_cases eq : (indexCell n q).val = i
      · have qp : q = p := (indexCell n).injective (Fin.ext (eq.trans ip.symm))
        rw [if_pos (by omega),qp]
      · rw [if_neg (by omega),prev q (by omega)]
  obtain ⟨t,z,loop,_,bound,_,_,_,cz,_,_,_,labels⟩ :=
    exec_range_bounds P X Y (dropTape tape 1) v body I (fun _ => 0) (fun i => cost i+2)
      (cur := 12) (last := 20) (one := 1) (base := 0) (m := n^2) (by decide)
      (by decide) (by omega) (by omega) r12 stop base.2.1 init step
  refine ⟨1+t,?_,z,.seq (.prim (.bin 20 .sub 20 1)) loop,cz.1,cz.2.2.1,
    fun p => labels p (indexCell n p).isLt⟩
  simp only [rangeCost,Finset.sum_add_distrib,total,Finset.sum_const,Finset.card_range,
    smul_eq_mul] at bound
  omega

end XYSort.RAM.Locate
end

-- Solutions.LocateSetup
section
namespace XYSort.RAM.Locate
theorem locate_space {n : ℕ} (P : Program) (hn : 4 ≤ n) (hf : 15 ≤ P.factor) :
    1+40*n^2 < radix P n := by
  have cube : 64 ≤ n^3 := Nat.pow_le_pow_left hn 3
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have bound : 64*n^2 ≤ n^5 :=
    (Nat.mul_le_mul_right _ cube).trans_eq (pow_add n 3 2).symm
  exact (show 1+40*n^2 ≤ n^5 by omega).trans_lt (radix_power_lt P n (by omega))

theorem setup_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (m : ℕ)
    (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (hm : m ≤ n^2) (h0 : s.reg 0 = n) (h32 : s.reg 32 = m) :
    ∃ t ≤ 30, ∃ z, Exec P X Y tape setup s t z ∧ z.mem = s.mem ∧ MS.Base n z ∧
      z.reg 2 = 1+4*n^2 ∧ z.reg 3 = m ∧ z.reg 12 = 0 ∧
      z.reg 18 = 1+5*n^2 ∧ z.reg 19 = 1+3*n^2 ∧ z.reg 20 = n^2 := by
  have cap := locate_space P hn hf
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have h1 : 1 < radix P n := by omega
  have h3 : 3 < radix P n := by omega
  have fm : m < radix P n := by omega
  have fn : n^2 < radix P n := by omega
  have off : 3*n^2 < radix P n := by omega
  have fc : 1+3*n^2 < radix P n := by omega
  have fb : 1+4*n^2 < radix P n := by omega
  have fa : 1+5*n^2 < radix P n := by omega
  have cb : 1+3*n^2+n^2 = 1+4*n^2 := by omega
  have ba : 1+4*n^2+n^2 = 1+5*n^2 := by omega
  refine ⟨10,by decide,_,straight_exec P X Y setupCode tape s,rfl,?_⟩
  simp (config := {decide := true}) only [MS.Base,setupCode,calculate,Prim.eval,Data.write,
    Op.eval,if_false,if_true,h0,h32,← pow_two,mul_one,cb,ba,Nat.zero_mod,
    Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt fm,Nat.mod_eq_of_lt fn,
    Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt fc,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fa,and_self]

end XYSort.RAM.Locate
end

-- Solutions.ChargedSample
section
namespace XYSort.Charged
open Finset
variable {n d s : ℕ} [NeZero d]
theorem bucket_log (n : ℕ) :
    Nat.clog 2 ((Lpar n)^5) ≤ 20 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : ell n ≤ 2^(k+2) := by
    have : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show k+2 = k+1+1 from rfl,pow_succ]
    omega
  have h : Nat.clog 2 ((Lpar n)^5) ≤ (k+2) * (2*5) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul,Lpar,← pow_mul (ell n)]
    exact Nat.pow_le_pow_left h₂ _
  change _ ≤ 20 * (k+1)
  omega

end XYSort.Charged
end

-- Solutions.LocateCost
section
namespace XYSort.RAM.Locate
open Finset
private theorem clog_twice {x y : ℕ} (h : x ≤ 2*y) :
    Nat.clog 2 x ≤ Nat.clog 2 y + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ']
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) y))

/-- All cells pay for a local window. Only the exceptional set pays
for a full binary search in the sample. -/
theorem fee_bound {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ n^2)
    (E : Finset (Cell n)) (he : E.card ≤ 26*n^2/Lpar n) :
    20*(n^2+1) + ∑ p : Cell n, fee m (6*(Lpar n)^2) (p ∈ E) ≤ 10000 * budget n := by
  have hn' : 2 ≤ n := by omega
  have hwin : Nat.clog 2 (2*(6*(Lpar n)^2)+1) ≤
      17*(Nat.log 2 (Nat.log 2 n)+1) := by
    apply (clog_twice (y := 2*(3*(Lpar n)^2)+1) (by omega)).trans
    exact (Nat.le_succ _).trans (Bucket.windowCost_bound hn')
  have full : Nat.clog 2 (m+1) ≤ 4*Lpar n :=
    (Nat.le_add_right _ 2).trans (Bucket.fullCost_bound hn' hm)
  have exceptional : E.card * (50*Nat.clog 2 (m+1)) ≤ 5200*n^2 := by
    calc
      _ ≤ (26*n^2/Lpar n)*(50*(4*Lpar n)) :=
        Nat.mul_le_mul he (Nat.mul_le_mul_left _ full)
      _ = 200*(26*n^2/Lpar n * Lpar n) := by ring
      _ ≤ 200*(26*n^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 5200*n^2 := by ring
  have total : (∑ p : Cell n, fee m (6*(Lpar n)^2) (p ∈ E)) =
      n^2 * (1400 + 50*Nat.clog 2 (2*(6*(Lpar n)^2)+1)) +
      E.card * (50*Nat.clog 2 (m+1)) := by
    unfold fee
    rw [sum_add_distrib,sum_ite_mem]
    simp [Cell,Fintype.card_prod,pow_two]
  rw [total]
  have affordable : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have positive : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have window := Nat.mul_le_mul_left (n^2) hwin
  unfold budget at affordable ⊢
  linarith only [positive,affordable,window,exceptional]

/-- The extra slot in a part increases the logarithm by at most one bit. -/
theorem part_cost {n : ℕ} (hn : 4 ≤ n) :
    Nat.log 2 ((Lpar n)^5+1) + 1 ≤ 50*(Nat.log 2 (Nat.log 2 n)+1) := by
  have he := (parameter_bounds (by omega : 2 ≤ n)).1
  have hp : 0 < (Lpar n)^5 := pow_pos (pow_pos (by omega : 0 < ell n) _) _
  have h := (Nat.log_le_clog 2 ((Lpar n)^5+1)).trans
    (clog_twice (y := (Lpar n)^5) (by omega))
  have hb := Charged.bucket_log n
  omega

end XYSort.RAM.Locate
end

-- Solutions.ExecFits
section
namespace XYSort.RAM
variable {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {body : Cmd} {s z : Data}
/-- Every structured command preserves the word bounds. Register writes
reduce modulo the radix, and stores only copy a register into memory. -/
theorem Exec.mem_fits (e : Exec P X Y tape body s t z)
    (h : ∀ i, s.mem i < radix P n) (r : ∀ i, s.reg i < radix P n) :
    (∀ i, z.mem i < radix P n) ∧ (∀ i, z.reg i < radix P n) := by
  induction e with
  | skip => exact ⟨h,r⟩
  | @prim tape s p =>
    have write (d v i : ℕ) : (s.write (radix P n) d v).reg i < radix P n := by
      simp only [Data.write]
      split
      · exact Nat.mod_lt _ (radix_pos P n)
      · exact r i
    cases p with
    | store a x =>
      refine ⟨fun i => ?_,r⟩
      simp only [Prim.eval,Data.store]
      split
      · exact r x
      · exact h i
    | _ => exact ⟨h,write _ _⟩
  | seq _ _ first second =>
    obtain ⟨hm,rm⟩ := first h r
    exact second hm rm
  | ifTrue _ _ ih => exact ih h r
  | ifFalse _ _ ih => exact ih h r
  | whileFalse => exact ⟨h,r⟩
  | whileTrue _ _ _ first rest =>
    obtain ⟨hm,rm⟩ := first h r
    exact rest hm rm

theorem Exec.initial_fits (e : Exec P X Y tape body (initial n) t z) :
    (∀ i, z.mem i < radix P n) ∧ (∀ i, z.reg i < radix P n) := by
  apply e.mem_fits (fun _ => radix_pos P n)
  intro i
  simp only [initial,start]
  split
  · exact input_fits P
  · exact radix_pos P n

end XYSort.RAM
end

-- Solutions.FuelSetup
section
namespace XYSort.RAM
variable {n : ℕ}
private theorem ceil_succ (hn : 0 < n) : Nat.clog 2 (n+1) = Nat.log 2 n + 1 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn.ne'))

theorem fuelTime_bound (hn : 0 < n) : fuelTime n ≤ 100*n^2 := by
  have le : Nat.clog 2 (Nat.log 2 n + 1) ≤ Nat.clog 2 (n+1) :=
    Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.log_le_self _ _))
  rw [ceil_succ hn] at le
  have lt := Nat.log_lt_self 2 hn.ne'
  have sq : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hn
  unfold fuelTime logTime
  rw [ceil_succ hn]
  omega

variable (P : Program)
private theorem fuel_space (C : ℕ) (hn : 0 < n) (hf : 15 ≤ P.factor)
    (hc : 0 < C) (hC : 100*C < 2^(P.factor-5)) :
    2*n+1 < radix P n ∧ C < radix P n ∧ C*budget n+1 < radix P n := by
  have cap : 100*C*n^3 < radix P n := by
    calc
      _ ≤ (n+1)^(P.factor-5) * (n+1)^3 := Nat.mul_le_mul
        (hC.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+1) _))
        (Nat.pow_le_pow_left (Nat.le_succ n) _)
      _ = (n+1)^(P.factor-5+3) := (pow_add _ _ _).symm
      _ ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ < _ := radix_lower P n
  have b : budget n ≤ n^3 := by
    rw [budget,pow_succ n 2]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt
      ((Nat.log_le_self 2 (Nat.log 2 n)).trans_lt (Nat.log_lt_self 2 hn.ne')))
  have bc := Nat.mul_le_mul_left C b
  have l₁ : C ≤ C * n^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  have l₂ : n ≤ C * n^3 :=
    (show n ≤ n^3 by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 3)).trans
      (Nat.le_mul_of_pos_left _ hc)
  rw [Nat.mul_assoc] at cap
  omega

variable (X Y : Fin n → ℝ)
private theorem exec_fuelFloor (tape : ℕ → Fin (radix P n)) (s : Data)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1)
    (h5 : s.reg 5 = Nat.clog 2 (Nat.log 2 n + 1)) (one : 1 < radix P n) :
    ∃ z, Exec P X Y tape fuelFloor s 2 z ∧ z.reg 0 = n ∧ z.reg 3 = 1 ∧
      z.reg 5 = Nat.log 2 (Nat.log 2 n) + 1 ∧ z.mem = s.mem := by
  have eq : max 1 (s.reg 5) = Nat.log 2 (Nat.log 2 n) + 1 := by
    rw [h5]
    by_cases h : Nat.log 2 n = 0
    · rw [h]; decide
    · rw [ceil_succ (Nat.pos_of_ne_zero h)]
      omega
  by_cases h : s.reg 5 ≤ s.reg 3
  · refine ⟨s.write (radix P n) 5 1,.ifTrue h (.prim _),h0,h3,?_,rfl⟩
    change 1 % radix P n = _
    rw [Nat.mod_eq_of_lt one]
    omega
  · exact ⟨s,.ifFalse h .skip,h0,h3,by omega,rfl⟩

private theorem exec_fuelFinish (tape : ℕ → Fin (radix P n)) (s : Data) (C : ℕ)
    (hc : 0 < C) (fit : C < radix P n) (space : C*budget n+1 < radix P n)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = Nat.log 2 (Nat.log 2 n) + 1) :
    ∃ z, Exec P X Y tape (straight (fuelFinish C)) s 6 z ∧ z.reg 0 = n ∧
      z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧ z.mem = s.mem ∧
      z.reg 41+1 < radix P n := by
  have one : 1 < radix P n := by omega
  have inp : n < radix P n := input_fits P
  have hb : budget n < radix P n :=
    (Nat.le_mul_of_pos_left _ hc).trans_lt (by omega)
  have sq : n*n < radix P n := by
    rw [← pow_two]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hb
  have total : C*budget n < radix P n := by omega
  rw [budget,pow_two] at hb total space ⊢
  refine ⟨_,straight_exec P X Y (fuelFinish C) tape s,?_⟩
  simp (config := {decide := true}) only [fuelFinish,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,h3,h5,mul_one,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt inp,
    Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt sq,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt total,
    space,and_self]

/-- The allowance is exact for every positive input length. Neither the
execution time nor the output registers depend on the tape. -/
theorem exec_fuelSetup (tape : ℕ → Fin (radix P n)) (C : ℕ)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C) (hC : 100*C < 2^(P.factor-5)) :
    ∃ z, Exec P X Y tape (fuelSetup C) (initial n) (fuelTime n) z ∧
      z.reg 0 = n ∧ z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧
      z.mem = (initial n).mem ∧ z.reg 41+1 < radix P n ∧ fuelTime n ≤ 100*n^2 := by
  obtain ⟨cap,fit,space⟩ := fuel_space P C hn hf hc hC
  have one : 1 < radix P n := by omega
  have arg : n+1 < radix P n := by omega
  have s₁ : 2^(Nat.clog 2 (n+1))+1 < radix P n := by
    rw [ceil_succ hn,pow_succ']
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')) 1).trans_lt cap
  have s₂ : 2^(Nat.clog 2 (Nat.log 2 n+1))+1 < radix P n :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.log_le_self 2 n)))) 1).trans_lt s₁
  let r := calculate P X Y tape (initial n) fuelInit
  have r0 : r.reg 0 = n := rfl
  have r1 : r.reg 1 = n+1 := by
    simp [r,fuelInit,calculate,Prim.eval,Data.write,Op.eval,initial,start,
      Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt arg]
  have r3 : r.reg 3 = 1 := Nat.mod_eq_of_lt one
  let t₁ := dropTape tape 2
  obtain ⟨a,log₁,a5,areg,am⟩ := exec_logSetup P X Y t₁ r r1 r3 s₁
  have a0 := (areg 0 (by decide) (by decide)).trans r0
  have a3 := (areg 3 (by decide) (by decide)).trans r3
  let t₂ := dropTape t₁ (logTime (n+1))
  let b := a.write (radix P n) 1 (a.reg 5 * a.reg 3)
  have mov : Exec P X Y t₂ (.bin 1 .mul 5 3) a 1 b := .prim _
  have b1 : b.reg 1 = Nat.log 2 n + 1 := by
    have le : Nat.log 2 n + 1 < radix P n :=
      (Nat.succ_le_succ (Nat.log_le_self _ _)).trans_lt arg
    simp [b,Data.write,a5,a3,ceil_succ hn,Nat.mod_eq_of_lt le]
  let t₃ := dropTape t₂ 1
  obtain ⟨u,log₂,u5,ureg,um⟩ := exec_logSetup P X Y t₃ b b1 a3 s₂
  let t₄ := dropTape t₃ (logTime (Nat.log 2 n+1))
  obtain ⟨v,adj,v0,v3,v5,vm⟩ := exec_fuelFloor P X Y t₄ u
    ((ureg 0 (by decide) (by decide)).trans a0)
    ((ureg 3 (by decide) (by decide)).trans a3) u5 one
  obtain ⟨z,fin,z0,z40,z41,z42,zm,zfit⟩ :=
    exec_fuelFinish P X Y (dropTape t₄ 2) v C hc fit space v0 v3 v5
  exact ⟨z,.seq (straight_exec P X Y fuelInit tape (initial n))
    (.seq log₁ (.seq mov (.seq log₂ (.seq adj fin)))),z0,z40,z41,z42,
    zm.trans (vm.trans (um.trans am)),zfit,fuelTime_bound hn⟩

end XYSort.RAM
end

-- Solutions.VerifiedFallback
section
namespace XYSort.RAM
open Finset
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
def safeTime (C : ℕ) (cmd : Cmd) := 210 + (clockCost cmd + 1)*(C+1)

theorem exec_verify (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n)
    (hmem : ∀ i, s.mem i < radix P n) :
    ∃ t ≤ 510*(n^2*(Nat.log 2 n+1)), ∃ z,
      Exec P X Y tape verifyOrSort s t z ∧ Ready X Y z ∧
      (StrictReady X Y s → t ≤ 110*n^2) := by
  obtain ⟨t,ht,u,exec,mem,zero,iff,_⟩ := checkCells_spec P X Y tape s hn hf h0 hmem
  let v := u.write (radix P n) 31 0
  have const : Exec P X Y (dropTape tape t) (.const 31 0) u 1 v := .prim _
  have v0 : v.reg 0 = n := zero
  have flag : v.reg 30 = u.reg 30 := rfl
  have v31 : v.reg 31 = 0 := by simp [v,Data.write]
  have sq : 0 < n^2 := by positivity
  have large : n^2 ≤ n^2*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  by_cases yes : StrictReady X Y s
  · have hf' : ¬ v.reg 30 ≤ v.reg 31 := by
      rw [flag,v31]
      exact Nat.not_le_of_lt (Nat.pos_of_ne_zero (iff.mpr yes))
    obtain ⟨f,mono,id⟩ := yes
    have ready := MS.ready_of_f X Y v v0 f mono (by
      intro i
      exact (congrFun mem _).trans (id i))
    exact ⟨t+(1+(1+0+1)),by omega,v,.seq exec (.seq const (.ifFalse hf' .skip)),ready,by omega⟩
  · have reject : v.reg 30 ≤ v.reg 31 := by
      rw [flag,v31,not_ne_iff.mp (mt iff.mp yes)]
    obtain ⟨k,hk,z,sort,ready⟩ := MS.fallback_correct P X Y
      (dropTape (dropTape (dropTape tape t) 1) 1) v hn hf v0
    exact ⟨t+(1+(1+k)),by omega,z,.seq exec (.seq const (.ifTrue reject sort)),ready,
      fun h => (yes h).elim⟩

end XYSort.RAM
end

-- Solutions.FinishMachine
section
namespace XYSort.RAM.Locate
open Finset
variable {n d : ℕ} [NeZero d]
theorem locate_correct : AllSpec locate :=
  all_correct (one_correct (many_correct (tight_correct probe_correct)) (binary_correct probe_correct))

set_option maxHeartbeats 1200000 in
theorem exec_finish (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h : Prepared P X Y s) :
    ∃ t ≤ 111000*budget n, ∃ z, Exec P X Y tape finish s t z ∧ StrictReady X Y z := by
  obtain ⟨d,inst,x,E,js,h0,h32,sample,probes,len,fit,small,close,gaps⟩ := h
  have hm := Label.sample_size_bound x
  have cap := locate_space P hn hf
  have sq : 1 ≤ n^2 := by nlinarith
  obtain ⟨i,ic,u,e,mem,base,h2,h3,h12,h18,h19,h20⟩ :=
    setup_correct P X Y tape s (sampleSize x) hn hf hm h0 h32
  have sm : Sample X Y x u (1+4*n^2) := by intro l; rw [mem,sample]
  have pr : ∀ p, Probes u (1+5*n^2+32*(indexCell n p).val) (js p) := by
    intro p l hl
    rw [mem,probes p l hl]
  obtain ⟨j,jc,v,f,vbase,v3,vm⟩ := locate_correct P X Y (dropTape tape i) x u
    (1+4*n^2) (1+5*n^2) (1+3*n^2) (6*(Lpar n)^2) E js
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) base h2 h3 h12 h18 h19 h20 sm pr len fit close
  have jb := jc.trans (fee_bound hn hm E small)
  let r := v.write (radix P n) 32 (v.reg 3 + v.reg 1)
  let w := dropTape (dropTape tape i) j
  have step : Exec P X Y w (.bin 32 .add 3 1) v 1 r := .prim _
  have r32 : r.reg 32 = sampleSize x + 1 := by
    simp only [r,Data.write,if_true,v3,vbase.2.1,Nat.mod_eq_of_lt
      (show sampleSize x+1 < radix P n by omega)]
  obtain ⟨l,lc,z,g,ok⟩ := Label.exec_sortLabels P X Y (dropTape w 1) r x ((Lpar n)^5)
    hn hf vbase.1 r32 vm gaps
  refine ⟨i+(j+(1+l)),?_,z,.seq e (.seq f (.seq step g)),ok⟩
  have lb := lc.trans (Nat.mul_le_mul_left _ (part_cost hn))
  have eq : 2000*n^2*(50*(Nat.log 2 (Nat.log 2 n)+1)) = 100000*budget n := by
    unfold budget
    ring
  rw [eq] at lb
  have pos : 1 ≤ budget n := sq.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem finish_safe : ClockSafe finish := by unfold ClockSafe; decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem finish_det : ClockDeterministic finish := by unfold ClockDeterministic; decide +kernel

end XYSort.RAM.Locate
end

-- Solutions.ReplayFixed
section
namespace XYSort.RAM
def Prim.fixed : Prim → Bool
  | .random _ => false
  | _ => true

def Cmd.fixed : Cmd → Bool
  | .skip => true
  | .prim p => p.fixed
  | .seq a b | .ifLE _ _ a b => a.fixed && b.fixed
  | .whileLE _ _ a => a.fixed

variable {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a : Data}
theorem Exec.replayFixed (h : Exec P X Y tape body s t a) (det : body.fixed = true)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other body s t a := by
  induction h generalizing other with
  | skip => exact .skip
  | prim p =>
    cases p <;> first | contradiction | exact .prim _
  | seq _ _ first second =>
    exact .seq (first (Bool.and_eq_true_iff.mp det).1 other)
      (second (Bool.and_eq_true_iff.mp det).2 _)
  | ifTrue h _ ih =>
    exact .ifTrue h (ih (Bool.and_eq_true_iff.mp det).1 _)
  | ifFalse h _ ih =>
    exact .ifFalse h (ih (Bool.and_eq_true_iff.mp det).2 _)
  | whileFalse h => exact .whileFalse h
  | whileTrue h _ _ ih loop =>
    exact .whileTrue h (ih det _) (loop det _)

theorem launched {C : ℕ} (h : Exec P X Y tape (fuelSetup C) s (fuelTime n) a) :
    Launched P X Y s a C := h.replayFixed rfl

end XYSort.RAM
end

-- Solutions.RadixInterface
section
namespace XYSort.RAM.Count
def RadixSpec (cmd : ℕ → Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e b : ℕ) (k : ℕ → ℕ) (xs : List ℕ) (t : ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    1 < K → K^t = radix P n → Even t →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x) ∧ (e+x < a ∨ a+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e 1 b → At s a xs → Keys s e k xs →
    ∃ u ≤ 110*(xs.length+K+2)*t, ∃ z ys, Exec P X Y tape (cmd t) s u z ∧ MS.Base n z ∧
      (∀ i, 28 < i → z.reg i = s.reg i) ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) →
           (i < a ∨ a+xs.length ≤ i) → z.mem i = s.mem i) ∧
      At z a ys ∧ ys.Perm xs ∧ ys.Pairwise (fun x y => k x ≤ k y)

end XYSort.RAM.Count
end

-- Solutions.RadixLoop
section
namespace XYSort.RAM.Count
open MS
private theorem advance_digit {n a d m K e w b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (ha : a < radix P n) (hb : b < radix P n) (zero : s.reg 9 = 0)
    (regs : Regs s a d m K e w b) :
    ∃ z, Exec P X Y tape (straight nextDigit) s 4 z ∧ z.mem = s.mem ∧
      Stable s z 28 ∧ Regs z b d m K e ((w*K) % radix P n) a := by
  obtain ⟨ra,rd,rm,rK,re,rw',rb⟩ := regs
  refine ⟨_,straight_exec P X Y nextDigit tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [nextDigit,calculate,Prim.eval,Data.write,
      show j ≠ 27 by omega,show j ≠ 2 by omega,show j ≠ 22 by omega,
      show j ≠ 28 by omega,if_false]
  · simp (config := {decide := true}) only [Regs,nextDigit,calculate,Prim.eval,Op.eval,Data.write,
      if_true,if_false,ra,rd,rm,rK,re,rw',rb,zero,add_zero,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,and_self]

private def bank (a b r : ℕ) := if Even r then a else b

private theorem bank_succ (a b r : ℕ) : bank a b (r+1) = bank b a r := by
  simp only [bank,Nat.even_add_one,ite_not]

/-- At iteration r the input buffer holds the list ordered by the low
r digits, and the next digit uses weight K^r. The final multiplication
is allowed to wrap to zero because no further pass reads its result. -/
theorem radix_correct {cmd : Cmd} (hp : DigitSpec cmd) : RadixSpec (radixLoop cmd) := by
  intro n P X Y tape s a d K e b k xs t ha hd hb hK size even ad ab db safe base regs ids keys
  have pos : 0 < K := by omega
  have steps (r : ℕ) (hr : r ≤ t) :
      ∃ u ≤ 110*(xs.length+K+2)*r, ∃ z, Exec P X Y tape (radixLoop cmd r) s u z ∧
        Stable s z 28 ∧
        (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) →
           (i < a ∨ a+xs.length ≤ i) → z.mem i = s.mem i) ∧
        Regs z (bank a b r) d xs.length K e (K^r % radix P n) (bank b a r) ∧
        At z (bank a b r) (sweeps xs k K r) := by
    induction r with
    | zero =>
      refine ⟨0,Nat.zero_le _,s,.skip,fun _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
      · simpa [bank,Nat.mod_eq_of_lt (by omega : 1 < radix P n)] using regs
      · simpa [bank,sweeps] using ids
    | succ r ih =>
      obtain ⟨u,uc,v,loop,keep,frame,vr,arr⟩ := ih (by omega)
      clear ih
      have perm := sweeps_perm xs k K r pos
      have len := perm.length_eq
      have fw : K^r < radix P n := (Nat.pow_lt_pow_right hK hr).trans_eq size
      rw [Nat.mod_eq_of_lt fw] at vr
      have vb : Base n v :=
        ⟨(keep 0 (by decide)).trans base.1,(keep 1 (by decide)).trans base.2.1,
          (keep 9 (by decide)).trans base.2.2⟩
      have banks : (bank a b r = a ∧ bank b a r = b) ∨
          (bank a b r = b ∧ bank b a r = a) := by
        unfold bank
        split <;> simp
      have key (x : ℕ) (hx : x ∈ sweeps xs k K r) : v.mem (e+x) = k x := by
        have hx' := perm.mem_iff.mp hx
        obtain ⟨_,_,outD,outB,outA⟩ := safe x hx'
        exact (frame _ outD outB outA).trans (keys _ hx')
      unfold Apart at ad ab db
      obtain ⟨j,jc,w,digitRun,ws,wf,wa⟩ := hp P X Y (dropTape tape u) v
        (bank a b r) d K e (K^r) (bank b a r) k (sweeps xs k K r)
        (by omega) hd (by omega) pos (pow_pos pos r) fw
        (by rw [len]; rcases banks with h|h <;> rw [h.1]; exact ad; exact db.symm)
        (by rw [len]; rcases banks with h|h <;> rw [h.1,h.2]; exact ab; exact ab.symm)
        (by rw [len]; rcases banks with h|h <;> rw [h.2]; exact db; exact ad.symm)
        (by
          intro x hx
          obtain ⟨h1,h2,h3,h4,h5⟩ := safe x (perm.mem_iff.mp hx)
          exact ⟨h1,h2,h3,by omega⟩)
        vb (by rw [len]; exact vr) arr key
      have wr : Regs w (bank a b r) d xs.length K e (K^r) (bank b a r) := by
        unfold Regs
        rw [ws 22 (by decide),ws 23 (by decide),ws 24 (by decide),ws 25 (by decide),
          ws 26 (by decide),ws 27 (by decide),ws 28 (by decide)]
        exact vr
      obtain ⟨z,next,zm,zs,zr⟩ := advance_digit P X Y (dropTape (dropTape tape u) j) w
        (by omega) (by omega) ((ws 9 (by decide)).trans vb.2.2) wr
      rw [Nat.mul_succ]
      refine ⟨u+(j+4),by omega,z,.seq loop (.seq digitRun next),?_,?_,?_,?_⟩
      · exact fun i hi => (zs i hi).trans ((ws i (by omega)).trans (keep i hi))
      · intro i di bi ai
        rw [zm,wf i di (by omega),frame i di bi ai]
      · rw [bank_succ,bank_succ,pow_succ]
        exact zr
      · rw [bank_succ,sweeps]
        intro i hi
        rw [zm]
        exact wa i hi
  obtain ⟨u,cost,z,run,keep,frame,_,arr⟩ := steps t le_rfl
  rw [bank,if_pos even] at arr
  refine ⟨u,cost,z,sweeps xs k K t,run,?_,fun i hi => keep i (.inr (.inr hi)),frame,
    arr,sweeps_perm xs k K t pos,sweeps_sorted xs k K t pos ?_⟩
  · exact ⟨(keep 0 (by decide)).trans base.1,(keep 1 (by decide)).trans base.2.1,
      (keep 9 (by decide)).trans base.2.2⟩
  · intro x hx
    rw [size]
    exact (safe x hx).2.1

end XYSort.RAM.Count
end

-- Solutions.RankedSample
section
namespace XYSort.RAM
open Finset
/-- Decode the first s row-major IDs of an array ordered by distinct
random words. The resulting list enumerates precisely the sample used
in the uniform-subset argument. -/
theorem ranked_sample {n B : ℕ} (k : ℕ → ℕ) (keys : Cell n → Fin B)
    (hk : ∀ p, k (indexCell n p).val = (keys p).val) (inj : Function.Injective keys)
    (ys : List ℕ) (perm : ys.Perm (List.range (n^2)))
    (sorted : ys.Pairwise (fun x y => k x ≤ k y)) (s : ℕ) (hs : s ≤ n^2) :
    ∃ xs : List (Cell n), xs.length = s ∧ xs.Nodup ∧
      (∀ p, p ∈ xs ↔ p ∈ firstWords s keys) ∧
      xs.map (fun p => (indexCell n p).val) = ys.take s := by
  let code := fun p => (indexCell n p).val
  have bound (i : {i // i ∈ ys.take s}) : i.val < n^2 :=
    List.mem_range.mp (perm.mem_iff.mp (List.mem_of_mem_take i.property))
  let xs := (ys.take s).attach.map (fun i => (indexCell n).symm ⟨i.val,bound i⟩)
  have back : xs.map code = ys.take s := by
    simp [xs,code,List.map_map,Function.comp_def]
  have len : xs.length = s := by
    rw [← List.length_map (f := code),back,List.length_take,perm.length_eq,List.length_range,
      min_eq_left hs]
  have nd : xs.Nodup := by
    apply List.Nodup.of_map code
    rw [back]
    exact (perm.nodup_iff.mpr List.nodup_range).sublist (List.take_sublist _ _)
  have mem (p : Cell n) : code p ∈ ys.take s ↔ p ∈ xs := by
    rw [← back]
    exact List.mem_map_of_injective (fun _ _ h => (indexCell n).injective (Fin.ext h))
  have card : xs.toFinset.card = s := (List.toFinset_card_of_nodup nd).trans len
  have sub : xs.toFinset ⊆ firstWords s keys := by
    intro p hp
    have hp' := (mem p).mpr (List.mem_toFinset.mp hp)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← card]
    apply card_lt_card
    refine ⟨?_,fun h => (lt_irrefl (keys p)) (mem_filter.mp (h hp)).2⟩
    intro q hq
    have low := (mem_filter.mp hq).2
    apply List.mem_toFinset.mpr
    apply (mem q).mp
    have all : code q ∈ ys.take s ++ ys.drop s := by
      rw [List.take_append_drop]
      exact perm.mem_iff.mpr (List.mem_range.mpr (indexCell n q).isLt)
    rcases List.mem_append.mp all with h|h
    · exact h
    · have high := sorted.rel_of_mem_take_of_mem_drop hp' h
      unfold code at high
      rw [hk,hk] at high
      exact (low.not_ge high).elim
  have cap : s ≤ Fintype.card (Cell n) := by
    rw [Fintype.card_congr (indexCell n),Fintype.card_fin]
    exact hs
  have eq := eq_of_subset_of_card_le sub ((firstWords_card keys cap inj).trans card.symm).le
  exact ⟨xs,len,nd,fun p => by rw [← eq,List.mem_toFinset],back⟩

end XYSort.RAM
end

-- Solutions.SortSample
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem sort_sample_setup (hn : 4 ≤ n) (sp : 1+6*n^2 < radix P n)
    (base : MS.Base n s) (h32 : s.reg 32 = sampleLength n) :
    ∃ u, Exec P X Y tape (straight sortSampleSetup) s 7 u ∧ MS.Base n u ∧
      (∀ j, 31 < j → u.reg j = s.reg j) ∧ u.mem = s.mem ∧
      MS.RoundRegs u (1+4*n^2) (1+5*n^2) (sampleLength n) 1 := by
  have small := sampleLength_le (by omega : 2 ≤ n)
  have sq := Nat.pow_le_pow_left hn 2
  have p1 : 1 < radix P n := by omega
  have p4 : 4 < radix P n := by omega
  have px : n^2 < radix P n := by omega
  have py : 4*n^2 < radix P n := by omega
  have pa : 1+4*n^2 < radix P n := by omega
  have pd : 1+4*n^2+n^2 < radix P n := by omega
  have pl : sampleLength n < radix P n := by omega
  refine ⟨_,straight_exec P X Y sortSampleSetup tape s,base,?_,rfl,?_⟩
  · intro j hj
    simp only [sortSampleSetup,calculate,Prim.eval,Data.write,show j ≠ 22 by omega,
      show j ≠ 23 by omega,show j ≠ 24 by omega,show j ≠ 25 by omega,if_false]
  · simp (config := {decide := true}) only [MS.RoundRegs,sortSampleSetup,calculate,Prim.eval,
      Data.write,Op.eval,if_false,if_true,base.1,base.2.1,base.2.2,h32,← pow_two,
      Nat.add_zero,Nat.mod_eq_of_lt p1,Nat.mod_eq_of_lt p4,Nat.mod_eq_of_lt px,
      Nat.mod_eq_of_lt py,Nat.mod_eq_of_lt pa,Nat.mod_eq_of_lt pd,Nat.mod_eq_of_lt pl,
      and_self,true_and,and_true]
    omega

private theorem sample_time (hn : 4 ≤ n) :
    7 + ((160*sampleLength n+16)*(Nat.log 2 (sampleLength n)+1)+2) ≤ 1000*n^2 := by
  have hn' : 2 ≤ n := by omega
  have small := sampleLength_le hn'
  obtain ⟨he,_,sc,_⟩ := parameter_bounds hn'
  have hd : 2*ell n ≤ sampleDenom n := by
    rw [sampleDenom,Lpar,← pow_mul]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < ell n) (by decide : 2 ≤ 2*4))
    rw [pow_two]
    exact Nat.mul_le_mul_right _ he
  have lg : Nat.log 2 (sampleLength n) ≤ sampleDenom n :=
    ((Nat.log_le_clog _ _).trans sc).trans hd
  have heavy : sampleLength n * Nat.log 2 (sampleLength n) ≤ n^2+1 :=
    (Nat.mul_le_mul_left _ lg).trans (Nat.div_mul_le_self _ _)
  have light := (Nat.log_le_self 2 (sampleLength n)).trans small
  have sq := Nat.pow_le_pow_left hn 2
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc 160]
  omega

theorem exec_sortSample (xs : List (Cell n)) (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (base : MS.Base n s) (h32 : s.reg 32 = sampleLength n)
    (len : xs.length = sampleLength n) (arr : MS.Arr s (1+4*n^2) xs) :
    ∃ t ≤ 1000*n^2, ∃ z ys, Exec P X Y tape sortSampleCmd s t z ∧ MS.Base n z ∧
      (∀ j, 31 < j → z.reg j = s.reg j) ∧
      (∀ i, i < 1+4*n^2 → z.mem i = s.mem i) ∧
      MS.Arr z (1+4*n^2) ys ∧ ys.Perm xs ∧ MS.Sorted X Y ys := by
  have sp : 1+6*n^2 < radix P n := by
    have sq := Nat.pow_le_pow_left hn 2
    have big : 16*n^2 ≤ n^4 := (Nat.mul_le_mul_right (n^2) sq).trans_eq (by ring)
    exact lt_of_le_of_lt (by omega) (radix_power_lt P n (a := 4) (by omega))
  have small := sampleLength_le (by omega : 2 ≤ n)
  obtain ⟨u,setup,ub,keep,mem,regs⟩ := sort_sample_setup P X Y tape s hn sp base h32
  obtain ⟨t,ht,z,ys,run,stable,frame,sorted⟩ :=
    MS.sort_correct P X Y (dropTape tape 7) u xs (1+4*n^2) (1+5*n^2)
      (by omega) (by omega) (by omega) (by omega) (by unfold MS.Apart; omega) ub
      (by rwa [len]) (fun i hi => by rw [mem]; exact arr i hi)
  rw [len] at ht
  refine ⟨7+t,(Nat.add_le_add_left ht 7).trans (sample_time hn),z,ys,
    .seq setup run,?_,?_,?_,sorted⟩
  · exact ⟨(stable 0 (by decide)).trans ub.1,(stable 1 (by decide)).trans ub.2.1,
      (stable 9 (by decide)).trans ub.2.2⟩
  · exact fun j hj => (stable j (by omega)).trans (keep j hj)
  · intro i hi
    rw [frame i (Or.inl hi) (Or.inl (by omega)),mem]

end XYSort.RAM
end

-- Solutions.SelectSort
section
namespace XYSort.RAM
variable {n : ℕ}
private theorem sample_arr {s : Data} {a m : ℕ} {xs : List (Cell n)} {ids : List ℕ}
    (atIds : Count.At s a ids)
    (code : xs.map (fun p => (indexCell n p).val) = ids.take m) :
    MS.Arr s a xs := by
  have pre : Count.At s a (ids.take m) := by
    intro i hi
    rw [List.getElem_take]
    exact atIds i (by rw [List.length_take] at hi; omega)
  rw [← code] at pre
  intro i hi
  have value := pre i (by simpa only [List.length_map] using hi)
  rw [List.getElem_map] at value
  exact value

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (keys : Cell n → Fin (radix P n)) (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (he : Even (P.factor+1)) (h0 : s.reg 0 = n) (h4 : s.reg 4 = sampleLength n)
    (h5 : s.reg 5 = scales n) (mem : ∀ p, s.mem (1+(indexCell n p).val) = (keys p).val)
    (inj : Function.Injective keys)
include hn hf he h0 h4 h5 mem inj
theorem exec_selectSort_preserve :
    ∃ t ≤ (2000+500*(P.factor+1))*n^2, ∃ z ys,
      Exec P X Y tape (selectSort P.factor) s t z ∧ MS.Base n z ∧
      z.reg 32 = sampleLength n ∧ z.reg 33 = scales n ∧
      (∀ i, i < 1+4*n^2 → z.mem i = s.mem i) ∧ MS.Arr z (1+4*n^2) ys ∧
      ys.length = sampleLength n ∧ ys.Nodup ∧
      (∀ p, p ∈ ys ↔ p ∈ firstWords (sampleLength n) keys) ∧ MS.Sorted X Y ys ∧
      ∀ i, 40 ≤ i → z.reg i = s.reg i := by
  let K := 2^(Nat.log 2 (n+1)+1)
  let k (x : ℕ) := s.mem (1+x)
  have cap : 1+6*n^2+K < radix P n := (Count.radixSetup_space P hn hf).1
  have small : K ≤ n^2 := (Count.radixSetup_space P hn hf).2
  have pos : 1 < K := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have size : K^(P.factor+1) = radix P n := by
    rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have key_fit (x : ℕ) (hx : x ∈ List.range (n^2)) : k x < radix P n := by
    let p := (indexCell n).symm ⟨x,List.mem_range.mp hx⟩
    have good : k (indexCell n p).val < radix P n := (mem p).trans_lt (keys p).isLt
    simpa only [p,Equiv.apply_symm_apply] using good
  obtain ⟨i,ic,u,init,ub,regs,ids,uf,u32,u33,ukeep⟩ :=
    Count.exec_radixSetup P X Y tape s hn hf h0 h4 h5
  obtain ⟨j,jc,v,ns,loop,vb,vkeep,vf,arr,perm,order⟩ :=
    Count.radix_correct Count.digit_pass_correct P X Y (dropTape tape i) u
      (1+4*n^2) (1+6*n^2) K 1 (1+5*n^2) k (List.range (n^2)) (P.factor+1)
      (by rw [List.length_range]; omega) cap (by rw [List.length_range]; omega) pos size he
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by
        intro x hx
        have := List.mem_range.mp hx
        rw [List.length_range]
        exact ⟨by omega,key_fit x hx,by omega,by omega,by omega⟩)
      ub (by rw [List.length_range]; exact regs) ids (by
        intro x hx
        have := List.mem_range.mp hx
        exact uf _ (Or.inl (by omega)))
  obtain ⟨xs,len,nd,members,code⟩ :=
    ranked_sample k keys mem inj ns perm order (sampleLength n) (sampleLength_le (by omega))
  have v32 := (vkeep 32 (by decide)).trans (u32.trans h4)
  obtain ⟨l,lc,z,ys,finish,zb,zkeep,zf,out,prm,sorted⟩ :=
    exec_sortSample P X Y (dropTape (dropTape tape i) j) v xs hn hf vb v32 len
      (sample_arr arr code)
  refine ⟨i+(j+l),?_,z,ys,.seq init (.seq loop finish),zb,
    (zkeep _ (by decide)).trans v32,
    (zkeep _ (by decide)).trans ((vkeep _ (by decide)).trans (u33.trans h5)),
    ?_,out,prm.length_eq.trans len,prm.nodup_iff.mpr nd,
    fun p => prm.mem_iff.trans (members p),sorted,?_⟩
  · rw [List.length_range] at jc
    have cost : j ≤ 500*(P.factor+1)*n^2 := by
      rw [mul_right_comm 500]
      exact jc.trans (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.add_mul]
    omega
  · intro x hx
    rw [zf x hx,vf x (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hx),uf x (Or.inl hx)]
  · intro x hx
    rw [zkeep x (by omega),vkeep x (by omega),ukeep x hx]

theorem exec_selectSort :
    ∃ t ≤ (2000+500*(P.factor+1))*n^2, ∃ z ys,
      Exec P X Y tape (selectSort P.factor) s t z ∧ MS.Base n z ∧
      z.reg 32 = sampleLength n ∧ z.reg 33 = scales n ∧
      (∀ i, i < 1+4*n^2 → z.mem i = s.mem i) ∧ MS.Arr z (1+4*n^2) ys ∧
      ys.length = sampleLength n ∧ ys.Nodup ∧
      (∀ p, p ∈ ys ↔ p ∈ firstWords (sampleLength n) keys) ∧ MS.Sorted X Y ys := by
  obtain ⟨t,tc,z,ys,run,base,r32,r33,fr,arr,len,nd,all,sort,_⟩ :=
    exec_selectSort_preserve P X Y tape s keys hn hf he h0 h4 h5 mem inj
  exact ⟨t,tc,z,ys,run,base,r32,r33,fr,arr,len,nd,all,sort⟩

end XYSort.RAM
end

-- Solutions.SampleEquality
section
namespace XYSort.RAM
/-- The tie-broken rank is injective, so sorting the sampled cells fixes
the same enumeration as the one used by the sampling argument. -/
theorem sample_ids {n d s : ℕ} [NeZero d] (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (E : Fin s → Cell n) (ys : List (Cell n))
    (enum : StrictMono (trueRank X Y ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (nd : ys.Nodup) (mem : ∀ p, p ∈ ys ↔ p ∈ chosenCells x)
    (sorted : MS.Sorted X Y ys) : ys = List.ofFn E := by
  have inj : Function.Injective E :=
    fun _ _ h => enum.injective (congrArg (trueRank X Y) h)
  have perm : ys.Perm (List.ofFn E) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_ofFn_ofInjective inj)).mpr
    intro p
    simp [mem,chosenCells,all,List.mem_ofFn]
  have order : MS.Sorted X Y (List.ofFn E) :=
    List.pairwise_ofFn.mpr (fun _ _ h => (enum h).le)
  exact List.Perm.eq_of_pairwise
    (fun _ _ _ _ h h' => trueRank_inj X Y (le_antisymm h h')) sorted order perm

/-- Read a sampled cell from the row-major IDs stored in memory. -/
theorem arr_ofFn {n s : ℕ} (z : Data) (b : ℕ) (E : Fin s → Cell n)
    (h : MS.Arr z b (List.ofFn E)) :
    ∀ i, z.mem (b+i.val) = (indexCell n (E i)).val := by
  intro i
  rw [h i.val (by simp),List.getElem_ofFn]

end XYSort.RAM
end

-- Solutions.TotalSample
section
namespace XYSort.RAM
private theorem cell_prefix {n m a : ℕ} {s : Data} {ids : List ℕ}
    (arr : Count.At s a ids) (perm : ids.Perm (List.range (n^2))) (hm : m ≤ n^2) :
    ∃ xs : List (Cell n), xs.length = m ∧ MS.Arr s a xs := by
  have len : ids.length = n^2 := perm.length_eq.trans List.length_range
  have valid (i : Fin m) : i.val < ids.length := i.isLt.trans_le (hm.trans_eq len.symm)
  have bound (i : Fin m) : ids[i.val]'(valid i) < n^2 :=
    List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem (valid i)))
  let f := fun i : Fin m => (indexCell n).symm ⟨ids[i.val]'(valid i),bound i⟩
  refine ⟨List.ofFn f,List.length_ofFn,?_⟩
  intro i hi
  rw [List.getElem_ofFn]
  simp only [f,Equiv.apply_symm_apply]
  exact arr i _

theorem exec_samplePrefix_all {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (he : Even (P.factor+1)) :
    ∃ t ≤ (2042+500*(P.factor+1))*n^2, ∃ z,
      Exec P X Y tape (samplePrefix P.factor) (initial n) t z ∧ z.reg 0 = n := by
  obtain ⟨s,decode,s0,_,s4,s5,_,keys,_⟩ := exec_decodedArrays P X Y hf hn tape
  let t₀ := dropTape tape (decodedTime n)
  let K := 2^(Nat.log 2 (n+1)+1)
  let k (x : ℕ) := s.mem (1+x)
  have cap : 1+6*n^2+K < radix P n := (Count.radixSetup_space P hn hf).1
  have small : K ≤ n^2 := (Count.radixSetup_space P hn hf).2
  have pos : 1 < K := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have size : K^(P.factor+1) = radix P n := by
    rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  obtain ⟨i,ic,u,init,ub,regs,ids,uf,u32,_⟩ :=
    Count.exec_radixSetup P X Y t₀ s hn hf s0 s4 s5
  obtain ⟨j,jc,v,ns,loop,vb,vkeep,_,arr,perm,_⟩ :=
    Count.radix_correct Count.digit_pass_correct P X Y (dropTape t₀ i) u
      (1+4*n^2) (1+6*n^2) K 1 (1+5*n^2) k (List.range (n^2)) (P.factor+1)
      (by rw [List.length_range]; omega) cap (by rw [List.length_range]; omega) pos size he
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by
        intro x hx
        have lt := List.mem_range.mp hx
        rw [List.length_range]
        exact ⟨by omega,(keys x lt).trans_lt (tape _).isLt,by omega,by omega,by omega⟩)
      ub (by rw [List.length_range]; exact regs) ids (by
        intro x hx
        have := List.mem_range.mp hx
        exact uf _ (Or.inl (by omega)))
  obtain ⟨xs,len,pre⟩ := cell_prefix arr perm (sampleLength_le (by omega : 2 ≤ n))
  have v32 := (vkeep 32 (by decide)).trans (u32.trans s4)
  obtain ⟨l,lc,z,ys,finish,zb,_⟩ :=
    exec_sortSample P X Y (dropTape (dropTape t₀ i) j) v xs hn hf vb v32 len pre
  refine ⟨decodedTime n+(i+(j+l)),?_,z,.seq decode (.seq init (.seq loop finish)),zb.1⟩
  rw [List.length_range] at jc
  have cost : j ≤ 500*(P.factor+1)*n^2 := by
    rw [mul_right_comm 500]
    exact jc.trans (Nat.mul_le_mul_right _ (by omega))
  have := decodedTime_le hn
  rw [Nat.add_mul]
  omega

end XYSort.RAM
end

-- Solutions.EmptySample
section
namespace XYSort.RAM
namespace EmptySample
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem high_two {z : Data} (e : Exec P X Y tape twoArrays (initial n) (arrayTime n) z)
    (bound : 1+n^2+n^2 < radix P n) : ∀ i, 1+n^2+n^2 ≤ i → z.mem i = 0 := by
  let B := radix P n
  have one : 1 < B := by change _ < radix P n; omega
  have sq : n*n < B := by change _ < radix P n; rw [← pow_two]; omega
  let s := (((initial n).write B 1 1).write B 2 (n*n)).write B 3 1
  have init : Exec P X Y tape
      (.seq (.const 1 1) (.seq (.bin 2 .mul 0 0) (.const 3 1))) (initial n) 3 s :=
    .seq (.prim (.const 1 1)) (.seq (.prim (.bin 2 .mul 0 0)) (.prim (.const 3 1)))
  have h1 : s.reg 1 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  have h2 : s.reg 2 = n^2 := by simp [s,Data.write,Nat.mod_eq_of_lt sq,pow_two]
  have h3 : s.reg 3 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  obtain ⟨p,first,p1,pr,_,pf⟩ := exec_fillWords P X Y (dropTape tape 3) s (m := n^2)
    (by decide) h1 (by omega) h3 (by omega)
  let r := p.write B 2 (p.reg 2 + p.reg 2)
  let tail := dropTape tape (3+(5*n^2+2))
  have double : Exec P X Y tail (.bin 2 .add 2 2) p 1 r := .prim _
  have r1 : r.reg 1 = 1+n^2 := p1
  have r2 : r.reg 2 = 1+n^2+n^2-1 := by
    have fit : n^2+n^2 < B := by change _ < radix P n; omega
    simp only [r,Data.write,if_true,pr 2 (by decide) (by decide),h2,Nat.mod_eq_of_lt fit]
    omega
  have r3 : r.reg 3 = 1 := (pr 3 (by decide) (by decide)).trans h3
  obtain ⟨v,second,_,_,_,vf⟩ :=
    exec_fillWords P X Y (dropTape tail 1) r (by omega) r1 r2 r3 bound
  have run : Exec P X Y tape twoArrays (initial n) ((3+(5*n^2+2))+(1+(5*n^2+2))) v :=
    .seq (.seq init first) (.seq double second)
  intro i hi
  rw [(e.unique run).2,vf i (Or.inr hi)]
  exact pf i (Or.inr (by omega))

private theorem cell_prefix {n m a : ℕ} {s : Data} {ids : List ℕ}
    (arr : Count.At s a ids) (perm : ids.Perm (List.range (n^2))) (hm : m ≤ n^2) :
    ∃ xs : List (Cell n), xs.length = m ∧ MS.Arr s a xs := by
  have len : ids.length = n^2 := perm.length_eq.trans List.length_range
  have valid (i : Fin m) : i.val < ids.length := i.isLt.trans_le (hm.trans_eq len.symm)
  have bound (i : Fin m) : ids[i.val]'(valid i) < n^2 :=
    List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem (valid i)))
  let f := fun i : Fin m => (indexCell n).symm ⟨ids[i.val]'(valid i),bound i⟩
  refine ⟨List.ofFn f,List.length_ofFn,?_⟩
  intro i hi
  rw [List.getElem_ofFn]
  simp only [f,Equiv.apply_symm_apply]
  exact arr i _

variable (s : Data)
private theorem sort_sample_setup (hn : 4 ≤ n) (sp : 1+6*n^2 < radix P n)
    (base : MS.Base n s) (h32 : s.reg 32 = sampleLength n) :
    ∃ u, Exec P X Y tape (straight sortSampleSetup) s 7 u ∧ MS.Base n u ∧
      (∀ j, 31 < j → u.reg j = s.reg j) ∧ u.mem = s.mem ∧
      MS.RoundRegs u (1+4*n^2) (1+5*n^2) (sampleLength n) 1 := by
  have small := sampleLength_le (by omega : 2 ≤ n)
  have sq := Nat.pow_le_pow_left hn 2
  have p1 : 1 < radix P n := by omega
  have p4 : 4 < radix P n := by omega
  have px : n^2 < radix P n := by omega
  have py : 4*n^2 < radix P n := by omega
  have pa : 1+4*n^2 < radix P n := by omega
  have pd : 1+4*n^2+n^2 < radix P n := by omega
  have pl : sampleLength n < radix P n := by omega
  refine ⟨_,straight_exec P X Y sortSampleSetup tape s,base,?_,rfl,?_⟩
  · intro j hj
    simp only [sortSampleSetup,calculate,Prim.eval,Data.write,show j ≠ 22 by omega,
      show j ≠ 23 by omega,show j ≠ 24 by omega,show j ≠ 25 by omega,if_false]
  · simp (config := {decide := true}) only [MS.RoundRegs,sortSampleSetup,calculate,Prim.eval,
      Data.write,Op.eval,if_false,if_true,base.1,base.2.1,base.2.2,h32,← pow_two,
      Nat.add_zero,Nat.mod_eq_of_lt p1,Nat.mod_eq_of_lt p4,Nat.mod_eq_of_lt px,
      Nat.mod_eq_of_lt py,Nat.mod_eq_of_lt pa,Nat.mod_eq_of_lt pd,Nat.mod_eq_of_lt pl,
      and_self,true_and,and_true]
    omega

private theorem high_sort (xs : List (Cell n)) (hn : 4 ≤ n) (sp : 1+6*n^2 < radix P n)
    (base : MS.Base n s) (h32 : s.reg 32 = sampleLength n)
    (len : xs.length = sampleLength n) (arr : MS.Arr s (1+4*n^2) xs) :
    ∃ t z, Exec P X Y tape sortSampleCmd s t z ∧
      ∀ i, 1+6*n^2 ≤ i → z.mem i = s.mem i := by
  have small := sampleLength_le (by omega : 2 ≤ n)
  obtain ⟨u,setup,ub,keep,mem,regs⟩ := sort_sample_setup P X Y tape s hn sp base h32
  obtain ⟨t,ht,z,ys,run,stable,frame,sorted⟩ :=
    MS.sort_correct P X Y (dropTape tape 7) u xs (1+4*n^2) (1+5*n^2)
      (by omega) (by omega) (by omega) (by omega) (by unfold MS.Apart; omega) ub
      (by rwa [len]) (fun i hi => by rw [mem]; exact arr i hi)
  refine ⟨_,z,.seq setup run,?_⟩
  intro i hi
  rw [frame i (Or.inr (by omega)) (Or.inr (by omega)),mem]

end EmptySample
open EmptySample in
theorem empty_sample {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {z : Data}
    (e : Exec P X Y tape (samplePrefix P.factor) (initial n) t z)
    (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (he : Even (P.factor+1)) :
    ∀ i, 1+7*n^2 ≤ i → z.mem i = 0 := by
  obtain ⟨s,decode,s0,_,s4,s5,_,keys,_,_,r,first,sf⟩ := exec_decodedArrays P X Y hf hn tape
  let t₀ := dropTape tape (decodedTime n)
  let K := 2^(Nat.log 2 (n+1)+1)
  let k (x : ℕ) := s.mem (1+x)
  have cap : 1+6*n^2+K < radix P n := (Count.radixSetup_space P hn hf).1
  have small : K ≤ n^2 := (Count.radixSetup_space P hn hf).2
  have pos : 1 < K := Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have size : K^(P.factor+1) = radix P n := by
    rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  obtain ⟨i,ic,u,init,ub,regs,ids,uf,u32,_⟩ :=
    Count.exec_radixSetup P X Y t₀ s hn hf s0 s4 s5
  obtain ⟨j,jc,v,ns,loop,vb,vkeep,vf,arr,perm,_⟩ :=
    Count.radix_correct Count.digit_pass_correct P X Y (dropTape t₀ i) u
      (1+4*n^2) (1+6*n^2) K 1 (1+5*n^2) k (List.range (n^2)) (P.factor+1)
      (by rw [List.length_range]; omega) cap (by rw [List.length_range]; omega) pos size he
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by unfold MS.Apart; rw [List.length_range]; omega)
      (by
        intro x hx
        have lt := List.mem_range.mp hx
        rw [List.length_range]
        exact ⟨by omega,(keys x lt).trans_lt (tape _).isLt,by omega,by omega,by omega⟩)
      ub (by rw [List.length_range]; exact regs) ids (by
        intro x hx
        have := List.mem_range.mp hx
        exact uf _ (Or.inl (by omega)))
  obtain ⟨xs,len,pre⟩ := cell_prefix arr perm (sampleLength_le (by omega : 2 ≤ n))
  have v32 := (vkeep 32 (by decide)).trans (u32.trans s4)
  obtain ⟨l,q,finish,qf⟩ :=
    high_sort P X Y (dropTape (dropTape t₀ i) j) v xs hn (by omega) vb v32 len pre
  have run : Exec P X Y tape (samplePrefix P.factor) (initial n) (decodedTime n+(i+(j+l))) q :=
    .seq decode (.seq init (.seq loop finish))
  have rf := high_two P X Y tape first (by omega)
  rw [List.length_range] at vf
  intro h hh
  rw [(e.unique run).2,qf _ (by omega),vf _ (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)),uf _ (Or.inr (by omega)),sf _ (Or.inr (by omega)),rf _ (by omega)]

end XYSort.RAM
end

-- Solutions.Recode
section
namespace XYSort.RAM
variable {n t : ℕ} {X Y : Fin n → ℝ} {s z : Data} {body : Cmd}
/-- Structured execution consults the word size but never fetches an
instruction from the ambient program. Its code array may be replaced. -/
theorem Exec.from_code (P : Program) {code : List Instr}
    {tape : ℕ → Fin (radix ⟨P.factor,code⟩ n)}
    (e : Exec ⟨P.factor,code⟩ X Y tape body s t z) : Exec P X Y tape body s t z := by
  induction e with
  | skip => exact .skip
  | prim p => cases p <;> exact .prim _
  | seq _ _ first second => exact .seq first second
  | ifTrue h _ yes => exact .ifTrue h yes
  | ifFalse h _ no => exact .ifFalse h no
  | whileFalse h => exact .whileFalse h
  | whileTrue h _ _ first rest => exact .whileTrue h first rest

theorem Exec.recode (P : Program) {c : Cmd} {tape : ℕ → Fin (radix P n)}
    (e : Exec (c.program P.factor) X Y tape body s t z) : Exec P X Y tape body s t z :=
  Exec.from_code P (code := c.code 0) e

end XYSort.RAM
end

-- Solutions.Analyzed
section
namespace XYSort.RAM
open Finset Filter Signed Cross
variable {n : ℕ}
def prefixCap (factor : ℕ) := 2042+500*(factor+1)

set_option maxHeartbeats 1200000 in
private theorem samples_at_zero (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 15 ≤ P.factor → Even (P.factor+1) → Segment P 0 (decodedArrays.code 0) →
      ∀ X Y : Fin n → ℝ, ∃ bad : Finset (Words P n (decodedTime n)),
        (bad.card:ℝ) / Fintype.card (Words P n (decodedTime n)) ≤
          3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 ∧
        ∀ w ∉ bad, ∃ u ≤ prefixCap P.factor*n^2, ∃ z,
          Exec P X Y (padWords P w) (samplePrefix P.factor) (initial n) u z ∧
          z.reg 0 = n ∧ Analyzed X Y C z := by
  filter_upwards [tape_to_solver C,eventually_ge_atTop 4] with n prev hn
  intro P hf he seg X Y
  obtain ⟨inst,ts,h⟩ := prev
  obtain ⟨ε,hε,E,enum,bad,prob,good⟩ := h P (decodedTime n) hf le_rfl seg X Y
  refine ⟨bad,prob,?_⟩
  intro w hw
  let tape := padWords P w
  obtain ⟨u,pre,_,_,_,_,_,_,_,_,_⟩ := exec_decodedArrays P X Y hf hn tape
  have eq := pre.runFrom_eq seg
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start,Nat.zero_add] at eq
  obtain ⟨pc,r0,r4,r5,dest,keys,inj,x,hx,same,more⟩ := good w hw
  change run P X Y (padWords P w) (decodedTime n) = _ at eq
  rw [eq] at r0 r4 r5 dest keys
  obtain ⟨l,cost,z,ys,exec,base,r32,r33,frame,arr,_,nd,mem,sorted⟩ :=
    exec_selectSort P X Y (dropTape tape (decodedTime n)) u (selectionKeys P X Y w)
      hn hf he r0 r4 r5 keys inj
  have ids : ys = List.ofFn (E x) := sample_ids X Y x (E x) ys (enum x hx).1
    (enum x hx).2 nd (by rw [same]; exact mem) sorted
  rw [ids] at arr
  have pr : Exec P X Y tape (samplePrefix P.factor) (initial n) (decodedTime n+l) z :=
    .seq pre exec
  refine ⟨decodedTime n+l,?_,z,pr,base.1,inst,
    base.1,r32,r33,empty_sample pr hn hf he,ε,hε,x,E x,decodeQueries (scales n) (queryWords P X Y w),
    hx,(enum x hx).1,(enum x hx).2,?_,arr_ofFn z _ (E x) arr,more⟩
  · change l ≤ (2000+500*(P.factor+1))*n^2 at cost
    unfold prefixCap
    rw [Nat.add_mul] at cost ⊢
    omega
  · intro i
    have si : i.val < n^2 := i.isLt.trans_le (sampleLength_le (by omega : 2 ≤ n))
    exact (frame _ (by omega)).trans (dest i)

theorem samples_analyzed (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 15 ≤ P.factor → Even (P.factor+1) →
      ∀ X Y : Fin n → ℝ, ∃ bad : Finset (Words P n (decodedTime n)),
        (bad.card:ℝ) / Fintype.card (Words P n (decodedTime n)) ≤
          3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 ∧
        ∀ w ∉ bad, ∃ u ≤ prefixCap P.factor*n^2, ∃ z,
          Exec P X Y (padWords P w) (samplePrefix P.factor) (initial n) u z ∧
          z.reg 0 = n ∧ Analyzed X Y C z := by
  filter_upwards [samples_at_zero C] with n hs
  intro P hf he X Y
  let S := decodedArrays.program P.factor
  have seg : Segment S 0 (decodedArrays.code 0) := Segment.whole S
  obtain ⟨bad,prob,good⟩ := hs S hf he seg X Y
  refine ⟨bad,prob,?_⟩
  intro w hw
  obtain ⟨u,hu,z,run,hz⟩ := good w hw
  exact ⟨u,hu,z,Exec.recode P (c:=decodedArrays) run,hz⟩

end XYSort.RAM
end

-- Solutions.PrefixGuard
section
namespace XYSort.RAM
private theorem three_fits {P : Program} (n : ℕ) (hf : 15 ≤ P.factor) : 3 < radix P n := by
  have he : 2 ≤ (P.factor+1)*(Nat.log 2 (n+1)+1) :=
    (show 2 ≤ P.factor+1 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (by decide : 3 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) he)

/-- The small-input branch takes two instructions. -/
theorem exec_prefixGuard_small {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (_hn : 0 < n) (hs : n ≤ 3) (hf : 15 ≤ P.factor) :
    ∃ t ≤ 5, ∃ z, Exec P X Y tape (prefixGuard P.factor) (initial n) t z ∧ z.reg 0 = n := by
  let s := (initial n).write (radix P n) 39 3
  have load : Exec P X Y tape (.const 39 3) (initial n) 1 s := .prim _
  have test : s.reg 0 ≤ s.reg 39 := by
    change n ≤ 3 % radix P n
    rwa [Nat.mod_eq_of_lt (three_fits n hf)]
  exact ⟨2,by decide,s,.seq load (.ifTrue test .skip),rfl⟩

/-- The three instructions before sampling restore the initial state.
The unconditional jump after sampling adds one more instruction. -/
theorem exec_prefixGuard_large {n t : ℕ} {z : Data} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (e : Exec P X Y (dropTape tape 3) (samplePrefix P.factor) (initial n) t z) :
    Exec P X Y tape (prefixGuard P.factor) (initial n) (t+4) z := by
  let s := (initial n).write (radix P n) 39 3
  have load : Exec P X Y tape (.const 39 3) (initial n) 1 s := .prim _
  have test : ¬s.reg 0 ≤ s.reg 39 := by
    change ¬ n ≤ 3 % radix P n
    rw [Nat.mod_eq_of_lt (three_fits n hf)]
    omega
  have restored : s.write (radix P n) 39 0 = initial n := by
    unfold s Data.write initial
    congr 1
    funext i
    by_cases hi : i = 39 <;> simp [hi,start]
  have reset : Exec P X Y (dropTape (dropTape tape 1) 1) (.const 39 0) s 1 (initial n) :=
    restored ▸ (show Exec P X Y (dropTape (dropTape tape 1) 1) (.const 39 0) s 1
      (s.write (radix P n) 39 0) from .prim _)
  have next : dropTape (dropTape (dropTape tape 1) 1) 1 = dropTape tape 3 := by
    funext i
    simp only [dropTape,← Nat.add_assoc]
  rw [show t+4 = 1+(1+(1+t)+1) by omega]
  exact .seq load (.ifFalse test (.seq reset (next.symm ▸ e)))

end XYSort.RAM
end

-- Solutions.RestartAfter
section
namespace XYSort.RAM
namespace Restart
/-- Registers whose values are known after a command. Across a branch or
loop, retain only those already defined on entry. -/
private def known : Cmd → List ℕ → List ℕ
  | .prim (.const d _), J | .prim (.bin d _ _ _), J => d :: J
  | .seq a b, J => known b (known a J)
  | _, J => J

private theorem kept {i : ℕ} (c : Cmd) (J : List ℕ) (h : i ∈ J) : i ∈ known c J := by
  induction c generalizing J with
  | prim p => cases p <;> simp [known,h]
  | seq a b ia ib => exact ib _ (ia J h)
  | _ => exact h

/-- Check that all source registers are initialized and that no
instruction touches the stored samples or their two metadata registers. -/
private def localCode : Cmd → List ℕ → Bool
  | .skip, _ => true
  | .prim (.const d _), _ => d != 32 && d != 33
  | .prim (.bin d _ x y), J => (d != 32 && d != 33) && (decide (x ∈ J) && decide (y ∈ J))
  | .prim _, _ => false
  | .seq a b, J => localCode a J && localCode b (known a J)
  | .ifLE x y a b, J =>
    (decide (x ∈ J) && decide (y ∈ J)) && (localCode a J && localCode b J)
  | .whileLE x y a, J => (decide (x ∈ J) && decide (y ∈ J)) && localCode a J

private def Match (J : List ℕ) (s a : Data) := ∀ j ∈ J, a.reg j = s.reg j

private def Saved (a b : Data) :=
  b.mem = a.mem ∧ b.reg 32 = a.reg 32 ∧ b.reg 33 = a.reg 33

private theorem Saved.trans {a b c : Data} (h : Saved a b) (g : Saved b c) : Saved a c :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩

private theorem match_write {J : List ℕ} {s a : Data} (h : Match J s a) (d B v : ℕ)
    (hd : d ≠ 32 ∧ d ≠ 33) :
    Match (d :: J) (s.write B d v) (a.write B d v) ∧ Saved a (a.write B d v) := by
  refine ⟨?_,rfl,if_neg hd.1.symm,if_neg hd.2.symm⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · simp [Data.write]
  · simp [Data.write,h i hi]

private theorem transfer {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z a : Data} {J : List ℕ}
    (e : Exec P X Y tape cmd s t z) (good : localCode cmd J = true) (h : Match J s a) :
    ∃ b, Exec P X Y tape cmd a t b ∧ Match (known cmd J) z b ∧ Saved a b := by
  induction e generalizing a J with
  | skip => exact ⟨_,.skip,h,rfl,rfl,rfl⟩
  | prim p =>
    refine ⟨_,.prim p,?_⟩
    cases p <;> simp only [localCode,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,
      Bool.false_eq_true] at good
    case const => exact match_write h _ _ _ good
    case bin d op i j =>
      simp only [Prim.eval,h i good.2.1,h j good.2.2]
      exact match_write h _ _ _ good.1
  | seq _ _ first rest =>
    obtain ⟨g₁,g₂⟩ := (Bool.and_eq_true _ _).mp good
    obtain ⟨b,eb,hb,sb⟩ := first g₁ h
    obtain ⟨c,ec,hc,sc⟩ := rest g₂ hb
    exact ⟨_,.seq eb ec,hc,sb.trans sc⟩
  | @ifTrue _ x y yes no _ _ _ guard _ ih =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨b,eb,hb,sb⟩ := ih good.2.1 h
    have g : a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.ifTrue g eb,fun j hj => hb j (kept yes J hj),sb⟩
  | @ifFalse _ x y yes no _ _ _ guard _ ih =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨b,eb,hb,sb⟩ := ih good.2.2 h
    have g : ¬a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.ifFalse g eb,fun j hj => hb j (kept no J hj),sb⟩
  | @whileFalse _ x y _ _ guard =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    have g : ¬a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.whileFalse g,h,rfl,rfl,rfl⟩
  | @whileTrue _ x y body _ _ _ _ _ guard _ _ first rest =>
    have ok := good
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at ok
    have g : a.reg x ≤ a.reg y := by rw [h x ok.1.1,h y ok.1.2]; exact guard
    obtain ⟨b,eb,hb,sb⟩ := first ok.2 h
    obtain ⟨c,ec,hc,sc⟩ := rest (a := b) good (fun j hj => hb j (kept body J hj))
    exact ⟨_,.whileTrue g eb ec,hc,sb.trans sc⟩

end Restart
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
/-- Reuse the exact allowance calculation starting in any state of the
sampling program with its input length still available. -/
theorem exec_fuel_after (tape : ℕ → Fin (radix P n)) (s : Data) (C : ℕ)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C) (hC : 100*C < 2^(P.factor-5))
    (hs : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (fuelSetup C) s (fuelTime n) z ∧
      z.reg 0 = n ∧ z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧
      z.mem = s.mem ∧ z.reg 41+1 < radix P n ∧ fuelTime n ≤ 100*n^2 ∧
      z.reg 32 = s.reg 32 ∧ z.reg 33 = s.reg 33 := by
  obtain ⟨a,run,a0,a40,a41,a42,_,space,bound⟩ := exec_fuelSetup P X Y tape C hn hf hc hC
  have init : Restart.Match [0] (initial n) s := by
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact hs
  obtain ⟨z,run',agree,mem,r32,r33⟩ := Restart.transfer run rfl init
  have eq := agree 41 (of_decide_eq_true rfl)
  exact ⟨z,run',(agree 0 (of_decide_eq_true rfl)).trans a0,(agree 40 (of_decide_eq_true rfl)).trans a40,
    eq.trans a41,(agree 42 (of_decide_eq_true rfl)).trans a42,mem,by rwa [eq],bound,r32,r33⟩

theorem exec_attempt_after (tape : ℕ → Fin (radix P n)) (s : Data) {C : ℕ} {cmd : Cmd}
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C)
    (hC : 100*C < 2^(P.factor-5)) (safe : ClockSafe cmd) (hs : s.reg 0 = n) :
    ∃ t ≤ (100+(clockCost cmd+1)*(C+1))*budget n, ∃ z,
      Exec P X Y tape (attempt C cmd) s t z ∧ z.reg 0 = n := by
  obtain ⟨a,setup,_,backup,fuel,_,_,space,cost,_⟩ := exec_fuel_after P X Y tape s C hn hf hc hC hs
  obtain ⟨t,z,exec,h0,_,_,bound⟩ :=
    exec_clockReload P X Y (dropTape tape (fuelTime n)) a cmd safe space backup
  have large : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have pos : 0 < budget n := (by positivity : 0 < n^2).trans_le large
  rw [fuel] at bound
  refine ⟨fuelTime n + t,?_,z,.seq setup exec,h0⟩
  rw [Nat.add_mul,Nat.mul_assoc (clockCost cmd+1),Nat.add_mul C,one_mul]
  exact Nat.add_le_add (by omega) (bound.trans (Nat.mul_le_mul_left _ (by omega)))

/-- A prefix run from the initial state provides the word bounds via
Exec.initial_fits. Its own runtime is separate from the bounds below. -/
theorem exec_safe_after (tape : ℕ → Fin (radix P n)) (s : Data) {C : ℕ} {cmd : Cmd}
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C)
    (hC : 100*C < 2^(P.factor-5)) (safe : ClockSafe cmd) (hs : s.reg 0 = n)
    (fit : (∀ i, s.mem i < radix P n) ∧ (∀ i, s.reg i < radix P n)) :
    ∃ t ≤ (safeTime C cmd + 400)*(n^2*(Nat.log 2 n+1)), ∃ z,
      Exec P X Y tape (safeBody C cmd) s t z ∧ Ready X Y z ∧
      ((∃ u y, Exec P X Y tape (attempt C cmd) s u y ∧ StrictReady X Y y) →
        t ≤ safeTime C cmd * budget n) := by
  obtain ⟨t,ht,u,first,h0⟩ := exec_attempt_after P X Y tape s hn hf hc hC safe hs
  obtain ⟨k,hk,z,last,ready,fast⟩ :=
    exec_verify P X Y (dropTape tape t) u hn hf h0 (first.mem_fits fit.1 fit.2).1
  refine ⟨t+k,?_,z,.seq first last,ready,?_⟩
  · have b : budget n ≤ n^2*(Nat.log 2 n+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self _ _) _)
    have h := ht.trans (Nat.mul_le_mul_left _ b)
    rw [show safeTime C cmd + 400 = (100+(clockCost cmd+1)*(C+1))+510 by unfold safeTime; omega,
      Nat.add_mul]
    exact Nat.add_le_add h hk
  · rintro ⟨v,y,e,valid⟩
    rw [← (first.unique e).2] at valid
    have large : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [show safeTime C cmd = (100+(clockCost cmd+1)*(C+1))+110 by unfold safeTime; omega,
      Nat.add_mul]
    exact Nat.add_le_add ht ((fast valid).trans (Nat.mul_le_mul_left _ large))

end XYSort.RAM
end

-- Solutions.ReplaySample
section
namespace XYSort.RAM
theorem Exec.deterministic_replay {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z : Data}
    (e : Exec P X Y tape cmd s t z) (det : ClockDeterministic cmd)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other cmd s t z := by
  induction e generalizing other with
  | skip => exact .skip
  | prim p => cases p <;> first | exact .prim _ | cases det
  | seq _ _ first second =>
    obtain ⟨da,db⟩ := (Bool.and_eq_true _ _).mp det
    exact .seq (first da other) (second db _)
  | ifTrue g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifTrue g (ih det.2.1 _)
  | ifFalse g _ ih =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    exact .ifFalse g (ih det.2.2 _)
  | whileFalse g => exact .whileFalse g
  | whileTrue g _ _ step loop =>
    have dc := ((Bool.and_eq_true _ _).mp det).2
    exact .whileTrue g (step dc _) (loop det _)

private theorem radix_det (k : ℕ) :
    ClockDeterministic (Count.radixLoop (Count.digitCmd Count.scatterCmd) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ClockDeterministic,Count.radixLoop,Cmd.clockDeterministic,Bool.and_eq_true]
    exact ⟨ih,by decide +kernel⟩

theorem selectSort_det (factor : ℕ) : ClockDeterministic (selectSort factor) := by
  rw [ClockDeterministic,selectSort,Cmd.clockDeterministic,Bool.and_eq_true,
    Cmd.clockDeterministic,Bool.and_eq_true]
  exact ⟨by decide +kernel,radix_det _,by decide +kernel⟩

theorem replay_sample {n t : ℕ} {P : Program} {X Y : Fin n → ℝ} {s : Data}
    {tape : ℕ → Fin (radix P n)}
    (e : Exec P X Y tape (samplePrefix P.factor) (initial n) t s)
    (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (other : ℕ → Fin (radix P n))
    (h : ∀ i < decodedTime n, tape i = other i) :
    decodedTime n ≤ t ∧ Exec P X Y other (samplePrefix P.factor) (initial n) t s := by
  obtain ⟨_,run,_⟩ := exec_decodedArrays P X Y hf hn tape
  unfold samplePrefix at e
  cases e with
  | seq first second =>
    have eq := (first.unique run).1
    exact ⟨by omega,.seq (first.replay other (by rw [eq]; exact h))
      (second.deterministic_replay (selectSort_det _) _)⟩

end XYSort.RAM
end

-- Solutions.LaunchFinish
section
namespace XYSort.RAM
/-- Starting at the actual setup state, a prepared sample and enough
remaining fuel suffice to finish under the clock and return a sorted array. -/
theorem launch_finish {n C : ℕ} {cmd : Cmd} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s a : Data) (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (safe : ClockSafe cmd)
    (setup : Exec P X Y tape (fuelSetup C) s (fuelTime n) a)
    (one : a.reg 42 = 1) (space : a.reg 41+1 < radix P n)
    (good : ∃ t z, Exec P X Y (dropTape tape (fuelTime n+1)) (clockCore cmd) a t z ∧
      111000*budget n ≤ z.reg 41 ∧ Locate.Prepared P X Y z) :
    ∃ u y, Exec P X Y tape (attempt C (.seq cmd Locate.finish)) s u y ∧ StrictReady X Y y := by
  obtain ⟨t,z,pre,fuel,prepared⟩ := good
  let w := dropTape tape (fuelTime n)
  have same : a.write (radix P n) 42 1 = a := by
    have he : (fun j => if j = 42 then 1 % radix P n else a.reg j) = a.reg := by
      funext j
      split
      · subst j
        rw [Nat.mod_eq_of_lt (by omega),one]
      · rfl
    exact congrArg (fun r => Data.mk r a.mem) he
  have init : Exec P X Y w (.const 42 1) a 1 a := by
    simpa only [same] using
      (show Exec P X Y w (.const 42 1) a 1 (a.write (radix P n) 42 1) from .prim _)
  have pre' : Exec P X Y (dropTape w 1) (clockCore cmd) a t z := by
    have eq : dropTape w 1 = dropTape tape (fuelTime n+1) := by
      funext i
      simp only [w,dropTape,Nat.add_assoc]
    rwa [eq]
  have first : Exec P X Y w (clock cmd) a (1+t) z := .seq init pre'
  obtain ⟨_,r,clocked,_,le,r42,_⟩ := exec_clock_full P X Y w a cmd safe space
  obtain rfl := (first.unique clocked).2
  let tail := dropTape (dropTape w 1) t
  obtain ⟨v,vc,_,post,f,hf',hz⟩ := Locate.exec_finish P X Y tail z hn hf prepared
  obtain ⟨u,y,sim,agree,_⟩ := post.clock_core_sim Locate.finish_safe Locate.finish_det
    (.refl _) r42 (vc.trans fuel) (by omega) tail
  have combo : Exec P X Y w (clock (.seq cmd Locate.finish)) a (1+(t+u)) y :=
    .seq init (.seq pre' sim)
  let d := y.write (radix P n) 0 (y.reg 40 * y.reg 42)
  have reload : Exec P X Y (dropTape w (1+(t+u))) (.bin 0 .mul 40 42) y 1 d := .prim _
  exact ⟨_,d,.seq setup (.seq combo reload),f,hf',
    fun i => (congrFun agree.mem _).trans (hz i)⟩

end XYSort.RAM
end

-- Solutions.AdaptiveTail
section
namespace XYSort.RAM
open Finset
/-- The second test's starting time, duration and bad set may all depend
on the initial tape prefix. Its window must start after that prefix. -/
theorem adaptive_tail (P : Program) (n m L : ℕ) (A : Finset (Words P n m)) (ε : ℝ)
    (hp : 0 ≤ ε) (Q : (ℕ → Fin (radix P n)) → Prop)
    (ok : ∀ w ∉ A, ∃ (i v : ℕ) (B : Finset (Words P n v)), m ≤ i ∧ i+v ≤ L ∧
      (B.card:ℝ) / Fintype.card (Words P n v) ≤ ε ∧
      ∀ tape, tapeSlice P n 0 m tape = w → tapeSlice P n i v tape ∉ B → Q tape) :
    ∃ D : Finset (Words P n (m+L)),
      (D.card:ℝ) / Fintype.card (Words P n (m+L)) ≤
        (A.card:ℝ)/Fintype.card (Words P n m) + ε ∧
      ∀ tape, tapeSlice P n 0 (m+L) tape ∉ D → Q tape := by
  classical
  have pos (t : ℕ) : (0:ℝ) < Fintype.card (Words P n t) := by
    have : Nonempty (Words P n t) := ⟨fun _ => ⟨0,radix_pos P n⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let N : ℝ := Fintype.card (Words P n L)
  have fiber (w : Words P n m) : ∃ F : Finset (Words P n L),
      (F.card:ℝ) ≤ (if w ∈ A then N else 0) + ε*N ∧
      ∀ tape, tapeSlice P n 0 m tape = w → tapeSlice P n m L tape ∉ F → Q tape := by
    by_cases hw : w ∈ A
    · refine ⟨univ,?_,fun _ _ ht => (ht (mem_univ _)).elim⟩
      rw [card_univ,if_pos hw]
      exact le_add_of_nonneg_right (mul_nonneg hp (pos L).le)
    obtain ⟨i,v,B,hmi,hL,hB,good⟩ := ok w hw
    let slot : Fin v → Fin L := fun j => ⟨i-m+j.val,by omega⟩
    have inj : Function.Injective slot := by
      intro j k he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    refine ⟨univ.filter (fun y : Words P n L => y ∘ slot ∈ B),?_,?_⟩
    · rw [if_neg hw,zero_add]
      exact (div_le_iff₀ (pos L)).mp ((slots_fraction (radix_pos P n) slot inj B).trans_le hB)
    · intro tape pref htail
      apply good tape pref
      intro bad
      apply htail
      have win : tapeSlice P n m L tape ∘ slot = tapeSlice P n i v tape := by
        funext j
        change tape (m+(i-m+j.val)) = tape (i+j.val)
        congr 1
        omega
      exact mem_filter.mpr ⟨mem_univ _,by rwa [win]⟩
  choose F bound good using fiber
  let e := Fin.appendEquiv (α := Fin (radix P n)) m L
  let D := univ.filter fun w : Words P n (m+L) => (e.symm w).2 ∈ F (e.symm w).1
  refine ⟨D,?_,?_⟩
  · have count : D.card = ∑ w, (F w).card := by
      unfold D
      rw [card_filter,← Equiv.sum_comp e,Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply,← card_filter]
      simp
    rw [count,Nat.cast_sum]
    apply (div_le_iff₀ (pos (m+L))).mpr
    refine (sum_le_sum fun w _ => bound w).trans ?_
    rw [sum_add_distrib,← sum_filter,show (univ.filter (fun w => w ∈ A)) = A by ext; simp,
      sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,Fintype.card_congr e.symm,
      Fintype.card_prod,Nat.cast_mul,add_mul,← mul_assoc (_/_),div_mul_cancel₀ _ (pos m).ne']
    unfold N
    rw [mul_left_comm ε]
  · intro tape ht
    apply good (tapeSlice P n 0 m tape) tape rfl
    intro bad
    apply ht
    have suf : (e.symm (tapeSlice P n 0 (m+L) tape)).2 = tapeSlice P n m L tape := by
      funext j
      change tape (0+(m+j.val)) = tape (m+j.val)
      rw [Nat.zero_add]
    exact mem_filter.mpr ⟨mem_univ _,by rw [suf]; exact bad⟩

end XYSort.RAM
end

-- Solutions.WholeMachine
section
namespace XYSort.RAM
open Finset Filter
variable {n : ℕ}
def totalConst (f C : ℕ) (cmd : Cmd) :=
  (prefixCap f + 5) + safeTime C (.seq cmd Locate.finish)

theorem safe_combined {middle : Cmd} (h : ClockSafe middle) :
    ClockSafe (.seq middle Locate.finish) :=
  (Bool.and_eq_true _ _).mpr ⟨h,Locate.finish_safe⟩

theorem exec_pre_all (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 0 < n) (hf : 15 ≤ P.factor) (he : Even (P.factor+1)) :
    ∃ t ≤ (prefixCap P.factor + 5)*n^2, ∃ z,
      Exec P X Y tape (prefixGuard P.factor) (initial n) t z ∧ z.reg 0 = n := by
  have pos : 1 ≤ n^2 := by change 0 < n^2; positivity
  rw [Nat.add_mul]
  by_cases sm : n ≤ 3
  · obtain ⟨t,ht,z,h⟩ := exec_prefixGuard_small P X Y tape hn sm hf
    exact ⟨t,by omega,z,h⟩
  have large : 4 ≤ n := by omega
  obtain ⟨t,ht,z,e,hz⟩ := exec_samplePrefix_all P X Y (dropTape tape 3) large hf he
  exact ⟨_,by unfold prefixCap; omega,z,exec_prefixGuard_large P X Y tape large hf e,hz⟩

theorem all_paths (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    {C : ℕ} {cmd : Cmd} (hn : 0 < n) (hf : 15 ≤ P.factor) (he : Even (P.factor+1))
    (safe : ClockSafe cmd) (hc : 0 < C) (hC : 100*C < 2^(P.factor-5)) :
    ∃ t ≤ (totalConst P.factor C cmd+400)*(n^2*(Nat.log 2 n+1)), ∃ z,
      Exec P X Y tape (completeBody P.factor C cmd) (initial n) t z ∧ Ready X Y z := by
  obtain ⟨i,ic,u,e,h0⟩ := exec_pre_all P X Y tape hn hf he
  obtain ⟨j,jc,z,g,ready,_⟩ := exec_safe_after P X Y (dropTape tape i) u hn hf hc hC
    (safe_combined safe) h0 e.initial_fits
  refine ⟨i+j,?_,z,.seq e g,ready⟩
  unfold totalConst
  rw [Nat.add_assoc,Nat.add_mul]
  exact Nat.add_le_add (ic.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) jc

theorem Analyzed.regs {X Y : Fin n → ℝ} {k : ℕ} {s : Data} (h : Analyzed X Y k s) :
    s.reg 0 = n ∧ s.reg 32 = sampleLength n ∧ s.reg 33 = scales n := by
  obtain ⟨_,h0,h32,h33,_⟩ := h
  exact ⟨h0,h32,h33⟩

theorem fast_path (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    {C t : ℕ} {cmd : Cmd} {s : Data}
    (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (safe : ClockSafe cmd) (hc : 0 < C)
    (hC : 100*C < 2^(P.factor-5)) (cost : t ≤ prefixCap P.factor*n^2)
    (pre : Exec P X Y (dropTape tape 3) (samplePrefix P.factor) (initial n) t s)
    (r0 : s.reg 0 = n) (r32 : s.reg 32 = sampleLength n) (r33 : s.reg 33 = scales n)
    (ok : ∀ a : Data, a.mem = s.mem → a.reg 0 = n → a.reg 32 = sampleLength n →
      a.reg 33 = scales n → a.reg 40 = n → a.reg 41 = C*budget n → a.reg 42 = 1 →
      a.reg 41+1 < radix P n → Launched P X Y s a C →
      ∃ u z, Exec P X Y (dropTape (dropTape tape (t+4)) (fuelTime n+1)) (clockCore cmd) a u z ∧
        111000*budget n ≤ z.reg 41 ∧ Locate.Prepared P X Y z) :
    ∃ r ≤ totalConst P.factor C cmd * budget n, ∃ z,
      Exec P X Y tape (completeBody P.factor C cmd) (initial n) r z := by
  have pos : 0 < n := by omega
  have start := exec_prefixGuard_large P X Y tape hn hf pre
  let w := dropTape tape (t+4)
  obtain ⟨a,init,h0,h40,h41,h42,mem,space,_,h32,h33⟩ :=
    exec_fuel_after P X Y w s C pos hf hc hC r0
  have good := ok a mem h0 (h32.trans r32) (h33.trans r33) h40 h41 h42 space (launched init)
  have done := launch_finish P X Y w s a hn hf safe init h42 space good
  obtain ⟨j,_,z,g,_,fast⟩ := exec_safe_after P X Y w s pos hf hc hC
    (safe_combined safe) r0 start.initial_fits
  refine ⟨t+4+j,?_,z,.seq start g⟩
  unfold totalConst
  rw [Nat.add_mul]
  apply Nat.add_le_add _ (fast done)
  have sq : 1 ≤ n^2 := by change 0 < n^2; positivity
  have le : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine le_trans ?_ (Nat.mul_le_mul_left _ le)
  rw [Nat.add_mul]
  omega

end XYSort.RAM
end

-- Solutions.MainBridge
section
namespace XYSort.RAM
open Filter Finset
private theorem sum_rates {n e : ℕ} (hn : 4 ≤ n) :
    (3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 + (e:ℝ)/(n:ℝ)^5)*(n:ℝ)^5 ≤
      ((e+6 : ℕ) : ℝ) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0:ℝ) < n := by linarith
  have le (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : 5 ≤ k) :
      a/(n:ℝ)^k*(n:ℝ)^5 ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hk) ha
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ (by positivity)]
  push_cast
  linarith [le 3 (by norm_num) 9 (by decide),le 1 (by norm_num) 10 (by decide),
    le 2 (by norm_num) 6 (by decide)]

private theorem slice_drop {n m : ℕ} {P : Program} {w : Words P n m}
    {tape : ℕ → Fin (radix P n)} (h : tapeSlice P n 0 m tape = w) :
    ∀ i < m, padWords P w i = tape i := by
  intro i hi
  rw [padWords,dif_pos hi,← h]
  simp only [tapeSlice,zero_add]

set_option maxHeartbeats 1200000 in
/-- Good initial words can result in different sort times. The fresh
window used by the next stage starts just after this data-dependent
time plus the cost of setting up the clock. -/
theorem MakesProbes.timed {cmd : Cmd} {C f e k : ℕ} (impl : MakesProbes cmd C f e k) :
    ∃ N, TimedCells (completeBody f C cmd) f (totalConst f C cmd)
      (totalConst f C cmd+400) (e+6) N := by
  obtain ⟨safe,hc,hf,he,hC,mid⟩ := impl
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((samples_analyzed k).and mid).and (eventually_ge_atTop 4))
  have four := (hN N le_rfl).2
  refine ⟨N,timedCells_of_paths hf (by omega) ?_⟩
  intro P n hn X Y
  constructor
  · exact fun tape => all_paths P X Y tape hn hf he safe hc hC
  intro big
  obtain ⟨⟨pre,⟨L,ok⟩⟩,hn4⟩ := hN n big
  obtain ⟨A,prob,good⟩ := pre P hf he X Y
  let bound := prefixCap f*n^2+1+(fuelTime n+1)+L
  let fast (tape : ℕ → Fin (radix P n)) := ∃ t ≤ totalConst f C cmd*budget n, ∃ z,
      Exec P X Y tape (completeBody f C cmd) (initial n) t z
  let Q (tail : ℕ → Fin (radix P n)) := ∀ tape, dropTape tape 3 = tail → fast tape
  have combine : ∃ D : Finset (Words P n (decodedTime n+bound)),
      (D.card:ℝ) / Fintype.card (Words P n (decodedTime n+bound)) ≤
        (A.card:ℝ) / Fintype.card (Words P n (decodedTime n)) + (e:ℝ)/(n:ℝ)^5 ∧
      ∀ tape, tapeSlice P n 0 (decodedTime n+bound) tape ∉ D → Q tape := by
    apply adaptive_tail P n (decodedTime n) bound A _ (by positivity) Q
    intro w hw
    obtain ⟨t,cost,s,run,_,analysis⟩ := good w hw
    obtain ⟨v,hv,B,hB,middle⟩ := ok X Y s analysis run.initial_fits.1
    let i := t+1+(fuelTime n+1)
    have tl := (replay_sample run hn4 hf _ (fun _ _ => rfl)).1
    change t ≤ prefixCap f*n^2 at cost
    refine ⟨i,v,B,by unfold i; omega,by unfold i bound; omega,hB,?_⟩
    rintro _ hw' htail tape rfl
    have run' := (replay_sample run hn4 hf _ (slice_drop hw')).2
    let other := dropTape (dropTape tape (t+4)) (fuelTime n+1)
    have eq : tapeSlice P n 0 v other = tapeSlice P n i v (dropTape tape 3) := by
      funext j
      simp only [tapeSlice,other,dropTape,i]
      congr 1
      omega
    obtain ⟨r0,r32,r33⟩ := analysis.regs
    exact fast_path P X Y tape hn4 hf safe hc hC cost run' r0 r32 r33
      (middle other (by change tapeSlice P n 0 v other ∉ B; rw [eq]; exact htail))
  obtain ⟨D,hd,fast'⟩ := combine
  refine ⟨3,decodedTime n+bound,D,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (hd.trans (add_le_add_left prob _))
      (by positivity)).trans (sum_rates hn4)
  · intro tape h
    have eq : tapeSlice P n 0 (decodedTime n+bound) (dropTape tape 3) =
        tapeSlice P n 3 (decodedTime n+bound) tape := by
      funext j; simp only [tapeSlice,dropTape,zero_add]
    exact fast' (dropTape tape 3) (by rwa [eq]) tape rfl



end XYSort.RAM
end

section
open XYSort XYSort.RAM
open Filter Finset
/-- The remaining existence obligation concerns only the generation of
the probes. The conclusion is the submitted theorem verbatim. -/
theorem solution (impl : ∃ cmd C f e k, MakesProbes cmd C f e k) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨cmd,C,f,e,k,h⟩ := impl
  obtain ⟨N,run⟩ := h.timed
  exact compiled_reduction ⟨_,_,_,_,_,_,timedCells_to_timedSort run⟩
end
