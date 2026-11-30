-- Prove2me | solution 2 for LindbladStructLearn.Mach.B.PARAM18_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:09.091642+00:00
-- url     : https://prove2.me/submissions/0f5b9a8e-7053-465c-b850-b13696f6fbf7

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma T13_spec {ε : ℝ} (hε : 0 < ε) : (∀ j < T13 ε, (2 : ℝ) ^ j * ε < 1) ∧ 1 ≤ (2 : ℝ) ^ (T13 ε) * ε := by
  constructor
  · intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (1 / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (1 / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [lt_div_iff₀ hε] at h2; linarith
  · have h1 : Real.logb 2 (1 / ε) ≤ (T13 ε : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ 2 ^ (T13 ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h2
    rw [div_le_iff₀ hε] at h2; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma MULP18_run (d a b c : ℕ) (hda : d ≠ a) (hdb : d ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hdc : d ≠ c)
    (y : MState) (N : ℕ) (hN : y.core.ptrs b = N) :
    Runs (MULP d a b c) y (fun u => u.core.ptrs = Function.update (Function.update y.core.ptrs d
      (y.core.ptrs a * N)) c N ∧ u.core.regs = y.core.regs ∧ u.core.mem = y.core.mem ∧
      u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations) (4 * N + 3) := by
  unfold MULP
  refine Runs.ins_pred (i := .core (.pset d 0)) trivial ?_ (by omega)
  refine Runs.ins_pred (i := .core (.pset c 0)) trivial ?_ (by omega)
  let Inv : ℕ → MState → Prop := fun j t => t.core.regs = y.core.regs ∧ t.core.mem = y.core.mem ∧
    t.intMem = y.intMem ∧ t.output = y.output ∧ t.durations = y.durations ∧
    t.core.ptrs d = y.core.ptrs a * j ∧ t.core.ptrs c = j ∧ ∀ q, q ≠ d → q ≠ c → t.core.ptrs q = y.core.ptrs q
  refine (Runs.forLoop (x := b) (y := c) Inv N 2 (fun j t ht => ?_) (fun j hj t ht => ?_) _ ?_).mono
    (fun u hu => ?_) (by omega)
  · exact ⟨by rw [ht.2.2.2.2.2.2.2 b hdb.symm hcb.symm, hN], ht.2.2.2.2.2.2.1⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ht
    refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
    simp only [sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨i1, i2, i3, i4, i5, ?_, ?_, fun q h1 h2 => ?_⟩
    · dsimp only; rw [Function.update_of_ne hdc, Function.update_self, i6, i8 a hda.symm hca.symm]; push_cast; ring
    · dsimp only; rw [Function.update_self, Function.update_of_ne hdc.symm, i7]; push_cast; ring
    · dsimp only; rw [Function.update_of_ne h2, Function.update_of_ne h1, i8 q h1 h2]
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun q h1 h2 => ?_⟩
    · simp only [ains_pset]; rw [Function.update_of_ne hdc, Function.update_self]; simp
    · simp only [ains_pset]; rw [Function.update_self]; simp
    · simp only [ains_pset]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  · obtain ⟨sT, ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩, rfl⟩ := hu
    simp only [tick_eq]
    refine ⟨?_, i1, i2, i3, i4, i5⟩
    funext q
    by_cases h1 : q = d
    · subst h1; rw [Function.update_of_ne hdc, Function.update_self, i6]
    · by_cases h2 : q = c
      · subst h2; rw [Function.update_self, i7]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, i8 q h1 h2]

example (q : ℕ) (h : q < 900 ∨ 932 ≤ q) : q ≠ 905 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
set_option maxHeartbeats 4000000 in
lemma DBL18_run (y : MState) (ε : ℝ) (hε : 0 < ε) (r302 : y.core.regs 302 = 1)
    (r306 : y.core.regs 306 = ε) (p310 : y.core.ptrs 310 = 0) (p311 : y.core.ptrs 311 = 1)
    (p10 : y.core.ptrs 10 = 0) :
    Runs (.loop 311 10 dbl18) y (fun u => u.core.ptrs 310 = T13 ε ∧ u.core.ptrs 311 = 0 ∧
      (∀ q, q ≠ 310 → q ≠ 311 → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ≠ 305 → q ≠ 306 → u.core.regs q = y.core.regs q) ∧
      u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations)
      ((T13 ε + 1) * (5 + 2) + 1) := by
  obtain ⟨hlt, hge⟩ := T13_spec hε
  set T := T13 ε with hTdef
  let Inv : ℕ → MState → Prop := fun j t => t.core.mem = y.core.mem ∧ t.intMem = y.intMem ∧
    t.output = y.output ∧ t.durations = y.durations ∧
    (∀ q, q ≠ 305 → q ≠ 306 → t.core.regs q = y.core.regs q) ∧
    (∀ q, q ≠ 310 → q ≠ 311 → t.core.ptrs q = y.core.ptrs q) ∧
    (j ≤ T → t.core.regs 306 = 2 ^ j * ε ∧ t.core.ptrs 310 = j ∧ t.core.ptrs 311 = 1) ∧
    (j = T + 1 → t.core.ptrs 310 = T ∧ t.core.ptrs 311 = 0)
  refine (Runs.loop (x := 311) (y := 10) Inv (T + 1) 5 (fun j hj t ht => ?_) (fun t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := ht
    obtain ⟨q306, q310, q311⟩ := i7 (by omega)
    have r302' : t.core.regs 302 = 1 := by rw [i5 302 (by norm_num) (by norm_num), r302]
    have p10' : t.core.ptrs 10 = 0 := by rw [i6 10 (by norm_num) (by norm_num), p10]
    refine ⟨by rw [q311, p10']; norm_num, ?_⟩
    refine Runs.of_fin (by simp [dbl18, sq, Stmt2.NoLoop, Plain]) ?_ ?_
    · by_cases hjT : j < T
      · have hc : ¬ (1 - 2 ^ j * ε ≤ (0 : ℝ)) := by have := hlt j hjT; linarith
        simp only [dbl18, sq, Stmt2.fin, rsu, rad, ps, pin, ains_sub, ains_add, ains_pset, ains_pinc, tick_eq]
        simp only [Function.update_self, r302', q306, if_neg hc]
        refine ⟨i1, i2, i3, i4, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun _ => ⟨?_, ?_, ?_⟩,
          fun h => absurd h (by omega)⟩
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, i5 q h1 h2]
        · simp [Function.update_of_ne h1, i6 q h1 h2]
        · simp [Function.update_apply, q306, pow_succ]; ring
        · simp [q310]
        · simp [q311]
      · have hjT' : j = T := by omega
        subst hjT'
        have hc : (1 - 2 ^ T * ε ≤ (0 : ℝ)) := by linarith
        simp only [dbl18, sq, Stmt2.fin, rsu, rad, ps, pin, ains_sub, ains_add, ains_pset, ains_pinc, tick_eq]
        simp only [Function.update_self, r302', q306, if_pos hc]
        refine ⟨i1, i2, i3, i4, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun h => absurd h (by omega),
          fun _ => ⟨?_, ?_⟩⟩
        · simp [Function.update_of_ne h1, i5 q h1 h2]
        · simp [Function.update_of_ne h2, i6 q h1 h2]
        · simp [q310]
        · simp
    · simp only [dbl18, sq, Stmt2.steps]
      split_ifs <;> simp [Stmt2.steps]
  · obtain ⟨-, -, -, -, -, i6, -, i10⟩ := ht
    rw [(i10 rfl).2, i6 10 (by norm_num) (by norm_num), p10]
  · refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ => ⟨by rw [r306]; simp, by rw [p310]; simp, p311⟩, fun h => absurd h (by omega)⟩
  · obtain ⟨sT, ⟨i1, i2, i3, i4, i5, i6, -, i10⟩, rfl⟩ := hu
    obtain ⟨q310, q311⟩ := i10 rfl
    exact ⟨q310, q311, i6, i5, i1, i2, i3, i4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
set_option maxHeartbeats 4000000 in
lemma MB18_run (y : MState) (v : ℕ → ℝ) (R c0 : ℝ) (M : ℕ) (hv : ∀ j, v (j + 1) = v j / R)
    (hM1 : 1 ≤ M) (hMv : v M ≤ c0) (hMlt : ∀ j, 1 ≤ j → j < M → ¬ v j ≤ c0)
    (r907 : y.core.regs 907 = R) (r908 : y.core.regs 908 = c0) (r909 : y.core.regs 909 = v 1)
    (p854 : y.core.ptrs 854 = 1) (p910 : y.core.ptrs 910 = 1) (p10 : y.core.ptrs 10 = 0) :
    Runs (.loop 910 10 mBody) y (fun u => u.core.ptrs 854 = M ∧ u.core.ptrs 910 = 0 ∧
      (∀ q, q ≠ 854 → q ≠ 910 → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ≠ 905 → q ≠ 909 → u.core.regs q = y.core.regs q) ∧
      u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations)
      (M * (5 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t => t.core.mem = y.core.mem ∧ t.intMem = y.intMem ∧
    t.output = y.output ∧ t.durations = y.durations ∧
    (∀ q, q ≠ 905 → q ≠ 909 → t.core.regs q = y.core.regs q) ∧
    (∀ q, q ≠ 854 → q ≠ 910 → t.core.ptrs q = y.core.ptrs q) ∧
    (j < M → t.core.regs 909 = v (j + 1) ∧ t.core.ptrs 854 = j + 1 ∧ t.core.ptrs 910 = 1) ∧
    (j = M → t.core.ptrs 854 = M ∧ t.core.ptrs 910 = 0)
  refine (Runs.loop (x := 910) (y := 10) Inv M 5 (fun j hj t ht => ?_) (fun t ht => ?_) y ?_).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, -⟩ := ht
    obtain ⟨q909, q854, q910⟩ := i7 hj
    have r907' : t.core.regs 907 = R := by rw [i5 907 (by norm_num) (by norm_num), r907]
    have r908' : t.core.regs 908 = c0 := by rw [i5 908 (by norm_num) (by norm_num), r908]
    have p10' : t.core.ptrs 10 = 0 := by rw [i6 10 (by norm_num) (by norm_num), p10]
    refine ⟨by rw [q910, p10']; norm_num, ?_⟩
    refine Runs.of_fin (by simp [mBody, sq, Stmt2.NoLoop, Plain]) ?_ ?_
    · by_cases hjM : j + 1 < M
      · have hc : ¬ (v (j + 1) - c0 ≤ (0 : ℝ)) := by have := hMlt (j + 1) (by omega) hjM; linarith
        simp only [mBody, sq, Stmt2.fin, rsu, rdi, ps, pin, ains_sub, ains_div, ains_pset, ains_pinc, tick_eq]
        simp only [Function.update_self, r908', q909, if_neg hc]
        refine ⟨i1, i2, i3, i4, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun _ => ⟨?_, ?_, ?_⟩,
          fun h => absurd h (by omega)⟩
        · dsimp only; rw [Function.update_of_ne h2, Function.update_of_ne h1, i5 q h1 h2]
        · dsimp only; rw [Function.update_of_ne h1, i6 q h1 h2]
        · dsimp only; rw [Function.update_self, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
            q909, r907', hv (j + 1)]
        · dsimp only; rw [Function.update_self, q854]; push_cast; ring
        · dsimp only; rw [Function.update_of_ne (by norm_num), q910]
      · have hjM' : j + 1 = M := by omega
        have hc : (v (j + 1) - c0 ≤ (0 : ℝ)) := by rw [hjM']; linarith
        simp only [mBody, sq, Stmt2.fin, rsu, rdi, ps, pin, ains_sub, ains_div, ains_pset, ains_pinc, tick_eq]
        simp only [Function.update_self, r908', q909, if_pos hc]
        refine ⟨i1, i2, i3, i4, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun h => absurd h (by omega),
          fun _ => ⟨?_, ?_⟩⟩
        · dsimp only; rw [Function.update_of_ne h1, i5 q h1 h2]
        · dsimp only; rw [Function.update_of_ne h2, i6 q h1 h2]
        · dsimp only; rw [Function.update_of_ne (by norm_num), q854, ← hjM']; push_cast; ring
        · dsimp only; rw [Function.update_self]
    · simp only [mBody, sq, Stmt2.steps]
      split_ifs <;> simp [Stmt2.steps]
  · obtain ⟨-, -, -, -, -, i6, -, i10⟩ := ht
    rw [(i10 rfl).2, i6 10 (by norm_num) (by norm_num), p10]
  · refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ => ⟨r909, by rw [p854]; simp, p910⟩, fun h => absurd h (by omega)⟩
  · obtain ⟨sT, ⟨i1, i2, i3, i4, i5, i6, -, i10⟩, rfl⟩ := hu
    obtain ⟨q854, q910⟩ := i10 rfl
    exact ⟨q854, q910, i6, i5, i1, i2, i3, i4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma POW18_run (y : MState) (m : ℕ) (p854 : y.core.ptrs 854 = m) (p905 : y.core.ptrs 905 = 0)
    (p922 : y.core.ptrs 922 = 1) :
    Runs (.loop 854 905 POW2b) y (fun u => u.core.ptrs 922 = 2 ^ m ∧ u.core.ptrs 905 = m ∧
      (∀ q, q ≠ 905 → q ≠ 922 → u.core.ptrs q = y.core.ptrs q) ∧ u.core.regs = y.core.regs ∧
      u.core.mem = y.core.mem ∧ u.intMem = y.intMem ∧ u.output = y.output ∧ u.durations = y.durations)
      (m * (2 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun j t => t.core.regs = y.core.regs ∧ t.core.mem = y.core.mem ∧
    t.intMem = y.intMem ∧ t.output = y.output ∧ t.durations = y.durations ∧
    (∀ q, q ≠ 905 → q ≠ 922 → t.core.ptrs q = y.core.ptrs q) ∧ t.core.ptrs 922 = 2 ^ j ∧ t.core.ptrs 905 = j
  refine (Runs.forLoop (x := 854) (y := 905) Inv m 2 (fun j t ht => ?_) (fun j hj t ht => ?_) _ ?_).mono
    (fun u hu => ?_) le_rfl
  · exact ⟨by rw [ht.2.2.2.2.2.1 854 (by norm_num) (by norm_num), p854], ht.2.2.2.2.2.2.2⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := ht
    refine Runs.of_fin (by simp [POW2b, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [POW2b, sq, Stmt2.steps])
    simp only [POW2b, sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick_eq]
    refine ⟨i1, i2, i3, i4, i5, fun q h1 h2 => ?_, ?_, ?_⟩
    · dsimp only; rw [Function.update_of_ne h1, Function.update_of_ne h2, i6 q h1 h2]
    · dsimp only; rw [Function.update_of_ne (by norm_num), Function.update_self, i7]; ring
    · dsimp only; rw [Function.update_self, Function.update_of_ne (by norm_num), i8]; push_cast; ring
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [p922], by simp [p905]⟩
  · obtain ⟨sT, ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩, rfl⟩ := hu
    exact ⟨i7, i8, i6, i1, i2, i3, i4, i5⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma vT18_succ (k d : ℕ) (β : ℝ) (j : ℕ) : vT18 k d β (j + 1) = vT18 k d β j / Rt18 k d β := by
  unfold vT18; rw [pow_succ, div_div]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma mOf_spec18 (k d : ℕ) (β ε : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hR : 2 ≤ Rt18 k d β) :
    1 ≤ mOf k d β ε ∧ vT18 k d β (mOf k d β ε) ≤ β * ε / 40 ∧
      ∀ j, 1 ≤ j → j < mOf k d β ε → ¬ vT18 k d β j ≤ β * ε / 40 := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ vT18 k d β m ≤ β * ε / 40 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (220 * ((k * d : ℕ) + 1) * rho18 k d / (β * ε / 40))
      (by linarith : (1 : ℝ) < Rt18 k d β)
    refine ⟨n + 1, by omega, ?_⟩
    have hR0 : 0 < Rt18 k d β := by linarith
    have hpos : 0 < β * ε / 40 := by positivity
    have h1 : Rt18 k d β ^ n ≤ Rt18 k d β ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    unfold vT18
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  unfold mOf
  rw [dif_pos hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj1 hj hv => Nat.find_min hex hj ⟨hj1, hv⟩⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma Fr18_step {s y u : MState} (h : Fr18 s y) (ho : u.output = y.output) (hd : u.durations = y.durations)
    (hi : u.intMem = y.intMem) (hm : u.core.mem = y.core.mem)
    (hp : ∀ q, NP18 q → u.core.ptrs q = y.core.ptrs q) (hr : ∀ q, NR18 q → u.core.regs q = y.core.regs q) :
    Fr18 s u :=
  ⟨ho.trans h.out, hd.trans h.dur, hi.trans h.int, hm.trans h.mem, fun q hq => (hp q hq).trans (h.ptrs q hq),
    fun q hq => (hr q hq).trans (h.regs q hq)⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma notPARAMp18 {q : ℕ} (hq : q ∉ PARAMp) : NP18 q := by
  unfold NP18
  simp only [PARAMp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, not_or, not_exists, not_and] at hq
  refine ⟨?_, hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2⟩
  by_contra h
  exact hq.2 (q - 900) (by omega) (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma notPARAMr18 {q : ℕ} (hq : q ∉ PARAMr) : NR18 q := by
  unfold NR18
  simp only [PARAMr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, not_or, not_exists, not_and] at hq
  refine ⟨?_, hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2⟩
  by_contra h
  exact hq.2 (q - 900) (by omega) (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_pset (s : MState) (q : ℕ) (c : ℤ) (x : ℕ) : (ains (.core (.pset q c)) s).core.ptrs x = if x = q then c else s.core.ptrs x := by
  simp only [ains_pset, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_pset (s : MState) (q : ℕ) (c : ℤ) : (ains (.core (.pset q c)) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_pset (s : MState) (q : ℕ) (c : ℤ) : (ains (.core (.pset q c)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_pset (s : MState) (q : ℕ) (c : ℤ) : (ains (.core (.pset q c)) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_pset (s : MState) (q : ℕ) (c : ℤ) : (ains (.core (.pset q c)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_pset (s : MState) (q : ℕ) (c : ℤ) : (ains (.core (.pset q c)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_padd (s : MState) (d a b : ℕ) (x : ℕ) : (ains (.pointerAdd d a b) s).core.ptrs x = if x = d then s.core.ptrs a + s.core.ptrs b else s.core.ptrs x := by
  simp only [ains_padd, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_padd (s : MState) (d a b : ℕ) : (ains (.pointerAdd d a b) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_padd (s : MState) (d a b : ℕ) : (ains (.pointerAdd d a b) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_padd (s : MState) (d a b : ℕ) : (ains (.pointerAdd d a b) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_padd (s : MState) (d a b : ℕ) : (ains (.pointerAdd d a b) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_padd (s : MState) (d a b : ℕ) : (ains (.pointerAdd d a b) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_pinc (s : MState) (q : ℕ) (x : ℕ) : (ains (.core (.pinc q)) s).core.ptrs x = if x = q then s.core.ptrs q + 1 else s.core.ptrs x := by
  simp only [ains_pinc, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_pinc (s : MState) (q : ℕ) : (ains (.core (.pinc q)) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_pinc (s : MState) (q : ℕ) : (ains (.core (.pinc q)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_pinc (s : MState) (q : ℕ) : (ains (.core (.pinc q)) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_pinc (s : MState) (q : ℕ) : (ains (.core (.pinc q)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_pinc (s : MState) (q : ℕ) : (ains (.core (.pinc q)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_pdec (s : MState) (q : ℕ) (x : ℕ) : (ains (.core (.pdec q)) s).core.ptrs x = if x = q then s.core.ptrs q - 1 else s.core.ptrs x := by
  simp only [ains_pdec, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_pdec (s : MState) (q : ℕ) : (ains (.core (.pdec q)) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_pdec (s : MState) (q : ℕ) : (ains (.core (.pdec q)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_pdec (s : MState) (q : ℕ) : (ains (.core (.pdec q)) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_pdec (s : MState) (q : ℕ) : (ains (.core (.pdec q)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_pdec (s : MState) (q : ℕ) : (ains (.core (.pdec q)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_ist (s : MState) (a b : ℕ) : (ains (.integerStore a b) s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_ist (s : MState) (a b : ℕ) : (ains (.integerStore a b) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_ist (s : MState) (a b : ℕ) (x : ℤ) : (ains (.integerStore a b) s).intMem x = if x = s.core.ptrs a then s.core.ptrs b else s.intMem x := by
  simp only [ains_istore, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_ist (s : MState) (a b : ℕ) : (ains (.integerStore a b) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_ist (s : MState) (a b : ℕ) : (ains (.integerStore a b) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_ist (s : MState) (a b : ℕ) : (ains (.integerStore a b) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_const (s : MState) (d : ℕ) (c : ℝ) : (ains (.core (.const d c)) s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_const (s : MState) (d : ℕ) (c : ℝ) (x : ℕ) : (ains (.core (.const d c)) s).core.regs x = if x = d then c else s.core.regs x := by
  simp only [ains_const, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_const (s : MState) (d : ℕ) (c : ℝ) : (ains (.core (.const d c)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_const (s : MState) (d : ℕ) (c : ℝ) : (ains (.core (.const d c)) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_const (s : MState) (d : ℕ) (c : ℝ) : (ains (.core (.const d c)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_const (s : MState) (d : ℕ) (c : ℝ) : (ains (.core (.const d c)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_div (s : MState) (d a b : ℕ) : (ains (.core (.div d a b)) s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_div (s : MState) (d a b : ℕ) (x : ℕ) : (ains (.core (.div d a b)) s).core.regs x = if x = d then s.core.regs a / s.core.regs b else s.core.regs x := by
  simp only [ains_div, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_div (s : MState) (d a b : ℕ) : (ains (.core (.div d a b)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_div (s : MState) (d a b : ℕ) : (ains (.core (.div d a b)) s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_div (s : MState) (d a b : ℕ) : (ains (.core (.div d a b)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_div (s : MState) (d a b : ℕ) : (ains (.core (.div d a b)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evP18_store (s : MState) (q i : ℕ) : (ains (.core (.store q i)) s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evR18_store (s : MState) (q i : ℕ) : (ains (.core (.store q i)) s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evI18_store (s : MState) (q i : ℕ) : (ains (.core (.store q i)) s).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evM18_store (s : MState) (q i : ℕ) (x : ℤ) : (ains (.core (.store q i)) s).core.mem x = if x = s.core.ptrs q then s.core.regs i else s.core.mem x := by
  simp only [ains_store, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evO18_store (s : MState) (q i : ℕ) : (ains (.core (.store q i)) s).output = s.output := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma evD18_store (s : MState) (q i : ℕ) : (ains (.core (.store q i)) s).durations = s.durations := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fP18_pset (s : MState) (q : ℕ) (c : ℤ) (x : ℕ) (h : x ≠ q) :
    (ains (.core (.pset q c)) s).core.ptrs x = s.core.ptrs x := by simp only [ains_pset, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fP18_padd (s : MState) (d a b : ℕ) (x : ℕ) (h : x ≠ d) :
    (ains (.pointerAdd d a b) s).core.ptrs x = s.core.ptrs x := by simp only [ains_padd, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fP18_pinc (s : MState) (q : ℕ) (x : ℕ) (h : x ≠ q) :
    (ains (.core (.pinc q)) s).core.ptrs x = s.core.ptrs x := by simp only [ains_pinc, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fP18_pdec (s : MState) (q : ℕ) (x : ℕ) (h : x ≠ q) :
    (ains (.core (.pdec q)) s).core.ptrs x = s.core.ptrs x := by simp only [ains_pdec, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fI18_ist (s : MState) (a b : ℕ) (x : ℤ) (h : x ≠ s.core.ptrs a) :
    (ains (.integerStore a b) s).intMem x = s.intMem x := by simp only [ains_istore, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma fM18_store (s : MState) (q i : ℕ) (x : ℤ) (h : x ≠ s.core.ptrs q) :
    (ains (.core (.store q i)) s).core.mem x = s.core.mem x := by simp only [ains_store, Function.update_of_ne h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
lemma Runs.st18 {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : ∀ t, t = s → Runs st t Q c) : Runs st s Q c := h s rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r prl
set_option maxHeartbeats 40000000 in
theorem PARAM18_run (s : MState) (n k K d : ℕ) (β η : ℝ) (hk : 1 ≤ k)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : 36 ≤ s.core.ptrs 12) (h14 : s.core.ptrs 14 = K)
    (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (m1 : s.core.mem 1 = β) (m2 : s.core.mem 2 = η) (i1 : s.intMem 1 = d)
    (hβ : 0 < β) (hε : 0 < 5 * 4 ^ k * η) (hε1 : 5 * 4 ^ k * η < 1) (hR : 2 ≤ Rt18 k d β) :
    Runs (PARAM18 k) s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ PARAMp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ PARAMr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a ≠ 1 → (a < -14 ∨ -2 < a) → u.intMem a = s.intMem a) ∧
      (∀ a, a ≠ 4 → a ≠ 5 → a ≠ 6 → u.core.mem a = s.core.mem a) ∧
      u.intMem 1 = T13 (5 * 4 ^ k * η) ∧
      u.intMem (-2) = recA k (s.core.ptrs 12) K ∧ u.intMem (-3) = u.intMem (-2) + n ∧
      u.intMem (-4) = u.intMem (-3) + n ∧ u.intMem (-5) = d ∧ u.intMem (-6) = mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-7) = u.intMem (-4) + n * d ∧ u.intMem (-8) = u.intMem (-7) + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-9) = u.intMem (-8) + k * d + 2 * K ∧
      u.intMem (-10) = u.intMem (-9) + LEAFi k (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-11) = frameS k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-12) = 3 + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-13) = 3 + mOf k d β (5 * 4 ^ k * η) + capB k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-14) = u.intMem (-8) + k * d ∧
      u.core.mem 4 = β / 2 ∧ u.core.mem 5 = β ∧ u.core.mem 6 = 4 ∧
      1 ≤ mOf k d β (5 * 4 ^ k * η) ∧
      vT18 k d β (mOf k d β (5 * 4 ^ k * η)) ≤ β * (5 * 4 ^ k * η) / 40)
      (PARAMcost k n K d β (5 * 4 ^ k * η)) := by
  classical
  obtain ⟨hm1, hmv, hmlt⟩ := mOf_spec18 k d β (5 * 4 ^ k * η) hβ hε hR
  generalize hm : mOf k d β (5 * 4 ^ k * η) = m at hm1 hmv hmlt ⊢
  apply Runs.mono
  case hQ => exact fun _ h => h

  unfold PARAM18
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y1 hy1
  have F1 : Fr18 s y1 := by
    rw [hy1]
    exact ⟨by simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq], by simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq], by simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq], by simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq],
      fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne],
      fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne]⟩
  apply Runs.seq
  · exact (DBL18_run y1 (5 * 4 ^ k * η) hε (by rw [hy1]; simp) (by rw [hy1]; simp [m2]; ring)
    (by rw [hy1]; simp) (by rw [hy1]; simp) (by rw [hy1]; simp [h10]))
  intro u1 hu1
  obtain ⟨a310, a311, af_p, af_r, amem, aint, aout, adur⟩ := hu1
  have F2 : Fr18 s u1 := Fr18_step F1 aout adur aint amem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; exact af_p q (by omega) (by omega))
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; exact af_r q (by omega) (by omega))
  apply Runs.seq
  · exact (MULP18_run 904 46 853 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) u1 d (by rw [af_p 853 (by norm_num) (by norm_num), hy1]; simp [i1]))
  intro u2 hu2
  obtain ⟨b_p, b_r, bmem, bint, bout, bdur⟩ := hu2
  have F3 : Fr18 s u2 := Fr18_step F2 bout bdur bint bmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [b_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [b_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y2 hy2
  have F4 : Fr18 s y2 := Fr18_step F3 (by rw [hy2]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy2]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy2]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy2]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy2]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy2]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MULP18_run 904 46 853 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) y2 d (by rw [hy2]; simp [b_p, af_p, hy1, i1]))
  intro u3 hu3
  obtain ⟨c_p, c_r, cmem, cint, cout, cdur⟩ := hu3
  have F5 : Fr18 s u3 := Fr18_step F4 cout cdur cint cmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [c_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [c_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y3 hy3
  have F6 : Fr18 s y3 := Fr18_step F5 (by rw [hy3]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy3]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy3]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy3]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy3]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy3]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MB18_run y3 (vT18 k d β) (Rt18 k d β) (β * (5 * 4 ^ k * η) / 40) m (vT18_succ k d β) hm1 hmv hmlt
      (by rw [hy3]; simp [c_r, hy2, b_r, b_p, af_r, af_p, hy1, m1, h46, Rt18, rho18] <;> ring)
      (by rw [hy3]; simp [c_r, hy2, b_r, af_r, hy1, m1, m2] <;> ring)
      (by rw [hy3]; simp [c_r, c_p, hy2, b_r, b_p, af_r, af_p, hy1, m1, h46, vT18, Rt18, rho18] <;> ring)
      (by rw [hy3]; simp) (by rw [hy3]; simp) (by rw [hy3]; simp [c_p, hy2, b_p, af_p, hy1, h10]))
  intro u4 hu4
  obtain ⟨d854, d910, d_p, d_r, dmem, dint, dout, ddur⟩ := hu4
  have F7 : Fr18 s u4 := Fr18_step F6 dout ddur dint dmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; exact d_p q (by omega) (by omega))
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; exact d_r q (by omega) (by omega))
  apply Runs.seq
  · exact (MULP18_run 911 14 18 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u4 (3 * k + 3)
      (by rw [d_p 18 (by norm_num) (by norm_num), hy3]; simp [c_p, hy2, b_p, af_p, hy1, h18]))
  intro u5 hu5
  obtain ⟨e_p, e_r, emem, eint, eout, edur⟩ := hu5
  have F8 : Fr18 s u5 := Fr18_step F7 eout edur eint emem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [e_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [e_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y4 hy4
  have F9 : Fr18 s y4 := Fr18_step F8 (by rw [hy4]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy4]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy4]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy4]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy4]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy4]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MULP18_run 914 0 853 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y4 d
      (by rw [hy4]; simp [e_p, d_p, hy3, c_p, hy2, b_p, af_p, hy1, i1]))
  intro u6 hu6
  obtain ⟨f_p, f_r, fmem, fint, fout, fdur⟩ := hu6
  have F10 : Fr18 s u6 := Fr18_step F9 fout fdur fint fmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [f_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [f_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y5 hy5
  have F11 : Fr18 s y5 := Fr18_step F10 (by rw [hy5]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy5]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy5]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy5]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy5]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy5]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MULP18_run 920 46 918 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y5 (m + 1) (by rw [hy5]; simp [f_p, hy4, e_p, d854]))
  intro u7 hu7
  obtain ⟨g_p, g_r, gmem, gint, gout, gdur⟩ := hu7
  have F12 : Fr18 s u7 := Fr18_step F11 gout gdur gint gmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [g_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [g_r])
  apply Runs.seq
  · exact (MULP18_run 921 920 919 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u7 (m + 2) (by rw [g_p, hy5]; simp [f_p, hy4, e_p, d854] <;> ring))
  intro u8 hu8
  obtain ⟨h_p, h_r, hmem, hint, hout, hdur⟩ := hu8
  have F13 : Fr18 s u8 := Fr18_step F12 hout hdur hint hmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [h_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [h_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y6 hy6
  have F14 : Fr18 s y6 := Fr18_step F13 (by rw [hy6]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy6]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy6]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy6]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy6]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy6]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (POW18_run y6 m (by rw [hy6]; simp [h_p, g_p, hy5, f_p, hy4, e_p, d854]) (by rw [hy6]; simp)
      (by rw [hy6]; simp))
  intro u9 hu9
  obtain ⟨i922, i905, i_p, i_r, imem, iint, iout, idur⟩ := hu9
  have F15 : Fr18 s u9 := Fr18_step F14 iout idur iint imem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; exact i_p q (by omega) (by omega))
    (fun q _ => by rw [i_r])
  apply Runs.seq
  · exact (MULP18_run 923 922 854 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) u9 m
      (by rw [i_p 854 (by norm_num) (by norm_num), hy6]; simp [h_p, g_p, hy5, f_p, hy4, e_p, d854]))
  intro u10 hu10
  obtain ⟨j_p, j_r, jmem, jint, jout, jdur⟩ := hu10
  have F16 : Fr18 s u10 := Fr18_step F15 jout jdur jint jmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [j_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [j_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y7 hy7
  have F17 : Fr18 s y7 := Fr18_step F16 (by rw [hy7]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy7]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy7]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy7]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy7]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy7]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MULP18_run 923 922 920 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y7 (k * (m + 1))
      (by rw [hy7]; simp [j_p, i_p, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, hy3, c_p, hy2, b_p, af_p, hy1, h46]))
  intro u11 hu11
  obtain ⟨l_p, l_r, lmem, lint, lout, ldur⟩ := hu11
  have F18 : Fr18 s u11 := Fr18_step F17 lout ldur lint lmem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [l_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [l_r])
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.st18; intro y8 hy8
  have F19 : Fr18 s y8 := Fr18_step F18 (by rw [hy8]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy8]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (by rw [hy8]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq]) (by rw [hy8]; simp only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq])
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [hy8]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
    (fun q hq => by obtain ⟨_, _, _, _, _, _⟩ := hq; rw [hy8]; simp (disch := omega) only [ains_pset, ains_padd, ains_istore, ains_pdec, ains_pinc, ains_const, ains_div, ains_store, ains_pcopy, ains_add, ains_sub, ains_mul, ains_load, ains_iload, ains_p2r, tick_eq, Function.update_of_ne])
  apply Runs.seq
  · exact (MULP18_run 926 854 925 905 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y8 (k * d + 2)
      (by rw [hy8]; simp [l_p, hy7, j_p, i_p, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, hy3, c_p, hy2, b_p, af_p,
        hy1, h46] <;> ring))
  intro u12 hu12
  obtain ⟨o_p, o_r, omem, oint, oout, odur⟩ := hu12
  have F20 : Fr18 s u12 := Fr18_step F19 oout odur oint omem
    (fun q hq => by obtain ⟨_, _, _, _, _, _, _⟩ := hq; rw [o_p, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun q _ => by rw [o_r])
  have P911 : u12.core.ptrs 911 = recA k (s.core.ptrs 12) K := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P912 : u12.core.ptrs 912 = recA k (s.core.ptrs 12) K + n := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P913 : u12.core.ptrs 913 = recA k (s.core.ptrs 12) K + n + n := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P853 : u12.core.ptrs 853 = d := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1]
  have P854 : u12.core.ptrs 854 = m := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1]
  have P914 : u12.core.ptrs 914 = recA k (s.core.ptrs 12) K + n + n + n * d := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P915 : u12.core.ptrs 915 = recA k (s.core.ptrs 12) K + n + n + n * d + m := by
    simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P916 : u12.core.ptrs 916 = recA k (s.core.ptrs 12) K + n + n + n * d + m + k * d := by
    simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P917 : u12.core.ptrs 917 = recA k (s.core.ptrs 12) K + n + n + n * d + m + k * d + 2 * K := by
    simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA] <;> ring
  have P924 : u12.core.ptrs 924 = recA k (s.core.ptrs 12) K + n + n + n * d + m + k * d + 2 * K + LEAFi k m := by
    simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, recA, LEAFi] <;> ring
  have P926 : u12.core.ptrs 926 = capB k d m := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1, capB] <;> ring
  have P310 : u12.core.ptrs 310 = T13 (5 * 4 ^ k * η) := by simp [o_p, hy8, l_p, hy7, j_p, i_p, i922, i905, hy6, h_p, g_p, hy5, f_p, hy4, e_p, d_p, d854, d910, hy3, c_p, hy2, b_p, af_p, a310, a311, hy1, h0, h10, h12, h14, h18, h46, i1]
  have R900 : u12.core.regs 900 = β := by simp [o_r, hy8, l_r, hy7, j_r, i_r, hy6, h_r, g_r, hy5, f_r, hy4, e_r, d_r, hy3, c_r, hy2, b_r, af_r, hy1, m1, m2]
  (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial); (apply Runs.ins_seq; trivial)
  apply Runs.ins
  · trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [evO18_pset, evO18_padd, evO18_pinc, evO18_pdec, evO18_ist, evO18_const, evO18_div, evO18_store]; exact F20.out
  · simp only [evD18_pset, evD18_padd, evD18_pinc, evD18_pdec, evD18_ist, evD18_const, evD18_div, evD18_store]; exact F20.dur
  · intro q hq
    have hq' := notPARAMp18 hq
    obtain ⟨_, _, _, _, _, _, _⟩ := hq'
    simp (disch := omega) only [fP18_pset, fP18_padd, fP18_pinc, fP18_pdec, evP18_ist, evP18_const, evP18_div, evP18_store]
    exact F20.ptrs q (notPARAMp18 hq)
  · intro q hq
    have hq' := notPARAMr18 hq
    obtain ⟨_, _, _, _, _, _⟩ := hq'
    simp (disch := omega) only [evR18_pset, evR18_padd, evR18_pinc, evR18_pdec, evR18_ist, evR18_const, evR18_div,
      evR18_store, if_neg]
    exact F20.regs q (notPARAMr18 hq)
  · intro a ha1 ha2
    simp (disch := ((try simp only [evP18_pset, evP18_padd, evP18_pinc, evP18_pdec, evP18_ist, evP18_const, evP18_div, evP18_store, ite_true, ite_false]) <;> omega)) only [fI18_ist, evI18_pset, evI18_padd, evI18_pinc, evI18_pdec, evI18_const, evI18_div, evI18_store]
    rw [F20.int]
  · intro a ha4 ha5 ha6
    simp (disch := ((try simp only [evP18_pset, evP18_padd, evP18_pinc, evP18_pdec, evP18_ist, evP18_const, evP18_div, evP18_store, ite_true, ite_false]) <;> omega)) only [fM18_store, evM18_pset, evM18_padd, evM18_pinc, evM18_pdec, evM18_ist, evM18_const, evM18_div]
    rw [F20.mem]
  all_goals try simp [evP18_pset, evP18_padd, evP18_pinc, evP18_pdec, evP18_ist, evP18_const, evP18_div, evP18_store, evR18_pset, evR18_padd, evR18_pinc, evR18_pdec, evR18_ist, evR18_const, evR18_div, evR18_store, evI18_pset, evI18_padd, evI18_pinc, evI18_pdec, evI18_ist, evI18_const, evI18_div, evI18_store, evM18_pset, evM18_padd, evM18_pinc, evM18_pdec, evM18_ist, evM18_const, evM18_div, evM18_store, P911, P912, P913, P853, P854, P914, P915, P916, P917, P924, P926,
    P310, R900, recA, LEAFi, frameS, capB, hm1, hmv]
  all_goals try (push_cast; ring)
  case hc =>
  subst hm; unfold PARAMcost; dsimp only; ring_nf; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s : MState) (n k K d : ℕ) (β η : ℝ) (hk : 1 ≤ k)
    (h0 : s.core.ptrs 0 = n) (h10 : s.core.ptrs 10 = 0) (h12 : 36 ≤ s.core.ptrs 12) (h14 : s.core.ptrs 14 = K)
    (h18 : s.core.ptrs 18 = 3 * k + 3) (h46 : s.core.ptrs 46 = k)
    (m1 : s.core.mem 1 = β) (m2 : s.core.mem 2 = η) (i1 : s.intMem 1 = d)
    (hβ : 0 < β) (hε : 0 < 5 * 4 ^ k * η) (hε1 : 5 * 4 ^ k * η < 1) (hR : 2 ≤ Rt18 k d β),
    Runs (PARAM18 k) s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ PARAMp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ PARAMr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a ≠ 1 → (a < -14 ∨ -2 < a) → u.intMem a = s.intMem a) ∧
      (∀ a, a ≠ 4 → a ≠ 5 → a ≠ 6 → u.core.mem a = s.core.mem a) ∧
      u.intMem 1 = T13 (5 * 4 ^ k * η) ∧
      u.intMem (-2) = recA k (s.core.ptrs 12) K ∧ u.intMem (-3) = u.intMem (-2) + n ∧
      u.intMem (-4) = u.intMem (-3) + n ∧ u.intMem (-5) = d ∧ u.intMem (-6) = mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-7) = u.intMem (-4) + n * d ∧ u.intMem (-8) = u.intMem (-7) + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-9) = u.intMem (-8) + k * d + 2 * K ∧
      u.intMem (-10) = u.intMem (-9) + LEAFi k (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-11) = frameS k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-12) = 3 + mOf k d β (5 * 4 ^ k * η) ∧
      u.intMem (-13) = 3 + mOf k d β (5 * 4 ^ k * η) + capB k d (mOf k d β (5 * 4 ^ k * η)) ∧
      u.intMem (-14) = u.intMem (-8) + k * d ∧
      u.core.mem 4 = β / 2 ∧ u.core.mem 5 = β ∧ u.core.mem 6 = 4 ∧
      1 ≤ mOf k d β (5 * 4 ^ k * η) ∧
      vT18 k d β (mOf k d β (5 * 4 ^ k * η)) ≤ β * (5 * 4 ^ k * η) / 40)
      (PARAMcost k n K d β (5 * 4 ^ k * η)) :=
  @LindbladStructLearn.Mach.B.PARAM18_run
end LindbladStructLearn.Mach.B
