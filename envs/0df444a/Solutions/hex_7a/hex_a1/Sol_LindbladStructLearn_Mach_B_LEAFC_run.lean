-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.LEAFC_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:16:32.227343+00:00
-- url     : https://prove2.me/submissions/442314af-bd3d-4913-ac83-d4b04fecc926

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_b7.hex_1e.Thm_LindbladStructLearn_Mach_B_LEAF_run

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
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma onePauli_mul (a b : Fin 4) :
    onePauli a * onePauli b = letterPhase a b • onePauli (letterMul a b) := by
  ext x y
  fin_cases a <;> fin_cases b <;> cases x <;> cases y <;>
    simp [onePauli, letterPhase, letterMul, Matrix.mul_apply]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tens_smul (c : Fin n → ℂ) (a : Fin n → Op Bool) :
    tens (fun i => c i • a i) = (∏ i, c i) • tens a := by
  ext x y
  simp [tens, Finset.prod_mul_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_mul (P Q : Pauli n) :
    pauliMatrix P * pauliMatrix Q = pauliPhase P Q • pauliMatrix (pauliProd P Q) := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul]
  simp_rw [onePauli_mul]
  rw [tens_smul]
  rfl
end LindbladStructLearn.AAux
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
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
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
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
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
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_eq (nc zc : ℕ → ℂ) (j : ℕ) :
    qcoef nc zc j = nc j - ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) := by
  rw [qcoef, Finset.sum_range (fun i => qcoef nc zc i * zc (j - i))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_unique (nc zc a : ℕ → ℂ) (hz : zc 0 = 1)
    (h : ∀ j, nc j = ∑ i ∈ Finset.range (j + 1), a i * zc (j - i)) : ∀ j, a j = qcoef nc zc j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [qcoef_eq, h j, Finset.sum_range_succ, Nat.sub_self, hz, mul_one]
    have : ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) = ∑ i ∈ Finset.range j, a i * zc (j - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    rw [this]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
theorem quot_coef (N Z : ℂ → ℂ) (hN : ContDiff ℂ ⊤ N) (hZ : ContDiff ℂ ⊤ Z) (hZ0 : Z 0 = 1) (j : ℕ) :
    ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun w => N w / Z w) 0 =
      qcoef (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i N 0)
        (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i Z 0) j := by
  set f : ℂ → ℂ := fun w => N w / Z w with hf
  refine qcoef_unique _ _ (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i f 0) (by simp [hZ0]) ?_ j
  intro j
  have hev : N =ᶠ[nhds 0] (f * Z) := by
    have hc : ∀ᶠ w in nhds (0 : ℂ), Z w ≠ 0 :=
      hZ.continuous.continuousAt.eventually_ne (by rw [hZ0]; exact one_ne_zero)
    filter_upwards [hc] with w hw
    simp only [hf, Pi.mul_apply]; field_simp
  have hfc : ContDiffAt ℂ (j : WithTop ℕ∞) f 0 := by
    have := (hN.contDiffAt (x := 0)).div (hZ.contDiffAt (x := 0)) (by rw [hZ0]; exact one_ne_zero)
    exact this.of_le le_top
  have hZc : ContDiffAt ℂ (j : WithTop ℕ∞) Z 0 := (hZ.contDiffAt).of_le le_top
  rw [hev.iteratedDeriv_eq, iteratedDeriv_mul hfc hZc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.cast_choose ℂ hij]
  have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (((j - i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((j.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_pauliMatrix (R : Pauli n) : ntr (pauliMatrix R) = if R = 0 then 1 else 0 := by
  have := ntr_pauli_eq' R 0
  rwa [pauliMatrix_zero, mul_one] at this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_one' : ntr (1 : Op (Qubits n)) = 1 := by
  rw [← pauliMatrix_zero, ntr_pauliMatrix, if_pos rfl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letter_comm (x y : Fin 4) :
    letterPhase y x = (if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then -1 else 1) * letterPhase x y ∧
      letterMul y x = letterMul x y := by
  fin_cases x <;> fin_cases y <;> simp [letterPhase, letterMul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauli_comm (a b : Pauli n) :
    pauliMatrix b * pauliMatrix a = csign a b • (pauliMatrix a * pauliMatrix b) := by
  rw [pauliMatrix_mul, pauliMatrix_mul, smul_smul]
  have e1 : pauliProd b a = pauliProd a b := by
    funext s; exact (letter_comm (a s) (b s)).2
  have e2 : pauliPhase b a = csign a b * pauliPhase a b := by
    unfold pauliPhase csign
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => (letter_comm (a s) (b s)).1
  rw [e1, e2]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma list_prod_mul_comm {α : Type*} (B : List α) (F : α → Op (Qubits n)) (s : α → ℂ) (x : Op (Qubits n))
    (h : ∀ j ∈ B, F j * x = s j • (x * F j)) :
    (B.map F).prod * x = (B.map s).prod • (x * (B.map F).prod) := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), mul_smul_comm, ← mul_assoc,
      h b List.mem_cons_self, smul_mul_assoc, mul_assoc, smul_smul, mul_comm (s b)]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma prod_map_split {α : Type*} (L1 L2 : List α) (i : α) (F F' : α → Op (Qubits n)) (x : Op (Qubits n))
    (s : α → ℂ) (hF : ∀ j ∈ L1 ++ L2, F' j = F j) (hi : F' i = F i * x)
    (hc : ∀ j ∈ L2, F j * x = s j • (x * F j)) :
    ((L1 ++ i :: L2).map F).prod * x = (L2.map s).prod • ((L1 ++ i :: L2).map F').prod := by
  have h1 : L1.map F' = L1.map F := List.map_congr_left fun j hj => hF j (List.mem_append_left _ hj)
  have h2 : L2.map F' = L2.map F := List.map_congr_left fun j hj => hF j (List.mem_append_right _ hj)
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, h1, h2, hi]
  rw [mul_assoc, mul_assoc, list_prod_mul_comm L2 F s x hc, mul_smul_comm, mul_smul_comm, mul_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma sorted_split {l : ℕ} (L : List (Fin l)) (hL : L.Pairwise (· < ·)) (i : Fin l) (hi : i ∈ L) :
    L = L.filter (fun j => decide (j < i)) ++ i :: L.filter (fun j => decide (i < j)) := by
  induction L with
  | nil => simp at hi
  | cons a t ih =>
    have hat := List.pairwise_cons.1 hL
    rcases List.mem_cons.1 hi with h | h
    · subst h
      have h1 : t.filter (fun j => decide (j < i)) = [] := by
        rw [List.filter_eq_nil_iff]; intro j hj; simp only [decide_eq_true_eq]
        exact not_lt.2 (hat.1 j hj).le
      have h2 : t.filter (fun j => decide (i < j)) = t := by
        rw [List.filter_eq_self]; intro j hj; simpa using hat.1 j hj
      simp [h1, h2]
    · have hai : a < i := hat.1 i h
      have := ih hat.2 h
      simp only [List.filter_cons, decide_eq_true_eq, if_pos hai, if_neg (not_lt.2 hai.le),
        List.cons_append]
      exact congrArg (a :: ·) this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {l : ℕ} (Qs : Fin l → Pauli n)
lemma pauli_sq (a : Pauli n) : pauliMatrix a * pauliMatrix a = 1 := by
  rw [pauliMatrix_mul]
  have e1 : pauliProd a a = 0 := by
    funext s; show letterMul (a s) (a s) = 0
    generalize a s = x; fin_cases x <;> rfl
  have e2 : pauliPhase a a = 1 := by
    unfold pauliPhase; refine Finset.prod_eq_one fun s _ => ?_
    generalize a s = x; fin_cases x <;> simp [letterPhase]
  rw [e1, e2, one_smul, pauliMatrix_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {l : ℕ} (Qs : Fin l → Pauli n)
theorem ordProd_mul (v : Finset (Fin l)) (i : Fin l) :
    ordProd Qs v * pauliMatrix (Qs i) = sgnv Qs v i • ordProd Qs (symmDiff v {i}) := by
  unfold ordProd sgnv
  have hsplit := sorted_split (List.finRange l) (List.pairwise_lt_finRange l) i (List.mem_finRange i)
  have key := prod_map_split ((List.finRange l).filter (fun j => decide (j < i)))
    ((List.finRange l).filter (fun j => decide (i < j))) i (fac Qs v) (fac Qs (symmDiff v {i}))
    (pauliMatrix (Qs i)) (fun j => if j ∈ v then csign (Qs i) (Qs j) else 1)
  rw [← hsplit] at key
  refine key ?_ ?_ ?_
  · intro j hj
    have hji : j ≠ i := by
      rcases List.mem_append.1 hj with h | h
      · have := (List.mem_filter.1 h).2; simp at this; exact ne_of_lt this
      · have := (List.mem_filter.1 h).2; simp at this; exact ne_of_gt this
    unfold fac
    simp [Finset.mem_symmDiff, hji]
  · unfold fac
    by_cases hv : i ∈ v
    · simp [Finset.mem_symmDiff, hv, pauli_sq]
    · simp [Finset.mem_symmDiff, hv]
  · intro j _
    unfold fac
    by_cases hv : j ∈ v
    · simp only [if_pos hv]; exact pauli_comm (Qs i) (Qs j)
    · simp [hv]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma ordProd_empty : ordProd Qs (∅ : Finset (Fin l)) = 1 := by
  unfold ordProd fac
  simp only [Finset.notMem_empty, if_false]
  induction (List.finRange l) with
  | nil => simp
  | cons a t ih => simp [ih]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
theorem pow_kap (c : Fin l → ℂ) (Y : Finset (Fin l)) (j : ℕ) :
    (∑ i ∈ Y, c i • pauliMatrix (Qs i)) ^ j = ∑ v : Finset (Fin l), kap Qs c Y j v • ordProd Qs v := by
  induction j with
  | zero =>
    rw [pow_zero]
    simp only [kap]
    rw [Finset.sum_eq_single (∅ : Finset (Fin l)) (fun b _ hb => by simp [hb]) (by simp),
      if_pos rfl, one_smul, ordProd_empty]
  | succ j ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have e1 : ∀ v : Finset (Fin l), kap Qs c Y j v • ordProd Qs v * ∑ i ∈ Y, c i • pauliMatrix (Qs i) =
        ∑ i ∈ Y, (kap Qs c Y j v * c i * sgnv Qs v i) • ordProd Qs (symmDiff v {i}) := by
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_smul_comm, ordProd_mul, smul_smul]
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i ∈ Y, ∑ v : Finset (Fin l), (kap Qs c Y j v * c i * sgnv Qs v i) • ordProd Qs (symmDiff v {i}) =
        ∑ w : Finset (Fin l), (c i * sgnv Qs (symmDiff w {i}) i * kap Qs c Y j (symmDiff w {i})) •
          ordProd Qs w := by
      intro i _
      refine Fintype.sum_equiv (sdEquiv i) _ _ fun v => ?_
      simp only [sdEquiv, Equiv.coe_fn_mk, symmDiff_symmDiff_cancel_right]
      congr 1; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul]
    rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
theorem ntr_pow_kap (X : Op (Qubits n)) (c : Fin l → ℂ) (Y : Finset (Fin l)) (j : ℕ) :
    ntr (X * (∑ i ∈ Y, c i • pauliMatrix (Qs i)) ^ j) =
      ∑ v : Finset (Fin l), kap Qs c Y j v * ntr (X * ordProd Qs v) := by
  rw [pow_kap, Finset.mul_sum]
  unfold ntr
  rw [Matrix.trace_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
lemma enc_eq_fin {l : ℕ} (v : Finset (Fin l)) :
    enc v = ∑ i : Fin l, (if i ∈ v then 1 else 0) * 2 ^ (i : ℕ) := by
  unfold enc
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ v)]
  simp [Finset.filter_mem_eq_inter]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
lemma enc_eq_equiv {l : ℕ} (v : Finset (Fin l)) : enc v = (finFunctionFinEquiv (bv v) : ℕ) := by
  rw [finFunctionFinEquiv_apply, enc_eq_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ v <;> simp [bv, h]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
lemma enc_lt {l : ℕ} (v : Finset (Fin l)) : enc v < 2 ^ l := by
  rw [enc_eq_equiv]; exact (finFunctionFinEquiv (bv v)).2
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
lemma dec_enc {l : ℕ} (v : Finset (Fin l)) : dec l (enc v) = v := by
  ext i
  have h := congrArg (fun f => (f i : ℕ)) ((finFunctionFinEquiv (m := 2) (n := l)).symm_apply_apply (bv v))
  simp only [finFunctionFinEquiv_symm_apply_val] at h
  rw [← enc_eq_equiv] at h
  simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h]
  by_cases hi : i ∈ v <;> simp [bv, hi]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
lemma enc_dec {l w : ℕ} (hw : w < 2 ^ l) : enc (dec l w) = w := by
  have h := (finFunctionFinEquiv (m := 2) (n := l)).apply_symm_apply ⟨w, hw⟩
  have e : bv (dec l w) = (finFunctionFinEquiv (m := 2) (n := l)).symm ⟨w, hw⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    simp only [bv, dec, Finset.mem_filter, Finset.mem_univ, true_and]
    have : w / 2 ^ (i : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    split_ifs with hb
    · simp [hb]
    · simp; omega
  rw [enc_eq_equiv, e, h]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
variable {n l : ℕ} (Qs : Fin l → Pauli n)
theorem kM_eq_kap (c : ℕ → ℂ) (cF : Fin l → ℂ) (hc : ∀ i : Fin l, c i = cF i) (sg : ℕ → ℕ → ℝ)
    (τ : ℕ → ℕ → ℕ)
    (hsg : ∀ w < 2 ^ l, ∀ i : Fin l, (sg w i : ℂ) = sgnv Qs (symmDiff (dec l w) {i}) i)
    (hτ : ∀ w < 2 ^ l, ∀ i : Fin l, τ w i = enc (symmDiff (dec l w) {i})) :
    ∀ j, ∀ w < 2 ^ l, kM l c sg τ j w = kap Qs cF Finset.univ j (dec l w) := by
  intro j
  induction j with
  | zero =>
    intro w hw
    simp only [kM, kap]
    by_cases h : w = 0
    · subst h; simp [dec]
    · rw [if_neg h, if_neg]
      intro he
      apply h
      rw [← enc_dec hw, he]; rfl
  | succ j ih =>
    intro w hw
    simp only [kM, kap]
    rw [Finset.sum_range (fun i => c i * (sg w i : ℂ) * kM l c sg τ j (τ w i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, hsg w hw i, hτ w hw i, ih _ (enc_lt _), dec_enc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.B
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma sum_range_pow_dec (f : Finset (Fin l) → ℂ) :
    ∑ v ∈ Finset.range (2 ^ l), f (dec l v) = ∑ V : Finset (Fin l), f V := by
  refine Finset.sum_nbij' (fun v => dec l v) (fun V => enc V) (by simp) (by simp [enc_lt]) ?_ ?_ (by simp)
  · intro v hv; exact enc_dec (Finset.mem_range.1 hv)
  · intro V _; exact dec_enc V
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma fm_eq (l : List ℕ) : List.flatMap (fun a : ℕ => ([((a : ℕ) : ℤ)] : List ℤ)) l =
    List.map (fun a : ℕ => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_eq (im : ℤ → ℤ) (q : ℤ) :
    sitesL im q = (List.range (im q).toNat).map (fun r : ℕ => im (q + 1 + r)) := by
  unfold sitesL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_congr (im im' : ℤ → ℤ) (q W : ℤ) (h : ∀ a, a < W → im a = im' a) (hq : q < W)
    (hr : ∀ r : ℕ, r < (im q).toNat → q + 1 + r < W) : sitesL im q = sitesL im' q := by
  rw [sitesL_eq, sitesL_eq, ← h q hq]
  refine List.map_congr_left fun r hr' => ?_
  exact h _ (hr r (List.mem_range.1 hr'))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma qsL_eq (im : ℤ → ℤ) (LC : ℤ) (l : ℕ) :
    qsL im LC l = (List.range l).map (fun a : ℕ => im (LC + a)) := by
  unfold qsL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma letAt_eq (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) :
    letAt im k q s = (List.range (im q).toNat).foldl (fstep im k q s) 0 := by
  unfold letAt
  rw [show (List.range (im q).toNat >>= fun a => (pure (a : ℤ) : List ℤ)) =
    (List.range (im q).toNat).map (fun a : ℕ => (a : ℤ)) from by
      simp only [List.bind_eq_flatMap]
      induction (List.range (im q).toNat) with
      | nil => rfl
      | cons a t ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl]
  rw [List.foldl_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma letAt_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (s : ℤ) (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : letAt im k q s = letAt im' k q s := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [letAt_eq, letAt_eq, ← h q (by omega)]
  refine List.foldl_ext _ _ _ fun acc r hr => ?_
  have hr' : (r : ℤ) < im q := by
    have := List.mem_range.1 hr; omega
  simp only [fstep]
  rw [h (q + 1 + r) (by omega), h (q + 1 + k + r) (by omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RecBelow_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : RecBelow im' k q W := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e := h q (by omega)
  exact ⟨by omega, by omega, h3, h4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma range_bind_cast (l : ℕ) : (List.range l >>= fun a => (pure (a : ℤ) : List ℤ)) =
    (List.range l).map (fun a : ℕ => (a : ℤ)) := by
  simp only [List.bind_eq_flatMap]
  induction (List.range l) with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl
end LindbladStructLearn.Mach.B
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
lemma toL_val {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : ((toL z : ℕ) : ℤ) = z := by
  simp only [toL]; rw [Nat.mod_eq_of_lt (by omega)]; omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
lemma toL_eq_zero {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : toL z = 0 ↔ z = 0 := by
  constructor
  · intro h; have := toL_val h0 h3; rw [h] at this; simp at this; omega
  · intro h; subst h; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
lemma toL_inj {a b : ℤ} (ha0 : 0 ≤ a) (ha3 : a ≤ 3) (hb0 : 0 ≤ b) (hb3 : b ≤ 3) : toL a = toL b ↔ a = b := by
  constructor
  · intro h; rw [← toL_val ha0 ha3, ← toL_val hb0 hb3, h]
  · intro h; rw [h]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma prod_rowP {M : Type*} [CommMonoid M] (hU : UOK U n) (g : Fin 4 → Fin 4 → M) (hg : g 0 0 = 1)
    (a b : ℕ → ℤ) :
    ∏ s : Fin n, g (rowP U a s) (rowP U b s) = ∏ u ∈ Finset.range U.length, g (toL (a u)) (toL (b u)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin n => ((s : ℕ) : ℤ) ∈ U)]
  have h2 : ∏ s ∈ Finset.univ.filter (fun s : Fin n => ¬ ((s : ℕ) : ℤ) ∈ U), g (rowP U a s) (rowP U b s) = 1 := by
    refine Finset.prod_eq_one fun s hs => ?_
    rw [Finset.mem_filter] at hs
    simp only [rowP, if_neg hs.2, hg]
  rw [h2, mul_one]
  have hmem : ∀ u ∈ Finset.range U.length, U[u]! ∈ U := by
    intro u hu
    rw [Finset.mem_range] at hu
    rw [getElem!_pos U u hu]; exact List.getElem_mem hu
  refine Finset.prod_bij' (fun s _ => U.idxOf ((s : ℕ) : ℤ))
    (fun u hu => ⟨(U[u]!).toNat, by have := (hU.2 _ (hmem u hu)); omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    simp only [Finset.mem_range]
    exact List.idxOf_lt_length_iff.2 hs.2
  · intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := (hU.2 _ (hmem u hu))
    simp only [Fin.val_mk]; rw [Int.toNat_of_nonneg this.1]; exact hmem u hu
  · intro s hs
    rw [Finset.mem_filter] at hs
    apply Fin.ext
    simp only [Fin.val_mk]
    have hlt := List.idxOf_lt_length_iff.2 hs.2
    rw [getElem!_pos U _ hlt, List.getElem_idxOf hlt]
    simp
  · intro u hu
    simp only [Fin.val_mk]
    have := (hU.2 _ (hmem u hu))
    rw [Int.toNat_of_nonneg this.1]
    rw [Finset.mem_range] at hu
    rw [getElem!_pos U u hu]
    exact List.Nodup.idxOf_getElem hU.1 u hu
  · intro s hs
    rw [Finset.mem_filter] at hs
    simp only [rowP, if_pos hs.2]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma foldl_neg (N : ℕ) (c : ℕ → Prop) [DecidablePred c] (r0 : ℝ) :
    (List.range N).foldl (fun r u => if c u then -r else r) r0 = r0 * ∏ u ∈ Finset.range N, (if c u then -1 else 1) := by
  induction N generalizing r0 with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.prod_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma csign_rowP (hU : UOK U n) (a b : ℕ → ℤ) (ha : LOK a U.length) (hb : LOK b U.length) :
    csign (rowP (n := n) U a) (rowP U b) = (Mach.B.csR a b U.length : ℂ) := by
  unfold csign
  rw [prod_rowP U hU (fun x y => if x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y then (-1 : ℂ) else 1) (by simp), Mach.B.csR,
    foldl_neg, one_mul]
  push_cast
  refine Finset.prod_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  obtain ⟨a0, a3⟩ := ha u hu'; obtain ⟨b0, b3⟩ := hb u hu'
  have e1 : toL (a u) ≠ 0 ↔ 0 < a u := by rw [Ne, toL_eq_zero a0 a3]; omega
  have e2 : toL (b u) ≠ 0 ↔ 0 < b u := by rw [Ne, toL_eq_zero b0 b3]; omega
  have e3 : toL (a u) ≠ toL (b u) ↔ a u ≠ b u := by rw [Ne, toL_inj a0 a3 b0 b3]
  by_cases h : 0 < a u ∧ 0 < b u ∧ a u ≠ b u
  · rw [if_pos (by rw [e1, e2, e3]; exact h), if_pos h]; push_cast; ring
  · rw [if_neg (by rw [e1, e2, e3]; exact h), if_neg h]; push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma pauliPhase_rowP (hU : UOK U n) (a b : ℕ → ℤ) :
    pauliPhase (rowP (n := n) U a) (rowP U b) =
      Complex.I ^ (∑ u ∈ Finset.range U.length, LindbladStructLearn.Mach.A1.phexp (toL (a u)) (toL (b u))) := by
  unfold pauliPhase
  rw [prod_rowP U hU letterPhase (by simp [letterPhase]), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [LindbladStructLearn.Mach.A1.letterPhase_eq]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma pauliProd_rowP (a b : ℕ → ℤ) :
    pauliProd (rowP (n := n) U a) (rowP U b) =
      rowP U (fun u => ((letterMul (toL (a u)) (toL (b u)) : ℕ) : ℤ)) := by
  funext s
  simp only [pauliProd, rowP]
  split_ifs
  · congr 1; apply Fin.ext; simp [toL]; omega
  · rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma rowP_eq_iff (hU : UOK U n) (a b : ℕ → ℤ) (ha : LOK a U.length) (hb : LOK b U.length) :
    rowP (n := n) U a = rowP U b ↔ ∀ u < U.length, a u = b u := by
  constructor
  · intro h u hu
    have hm : U[u]! ∈ U := by rw [getElem!_pos U u hu]; exact List.getElem_mem hu
    have hx := hU.2 _ hm
    have := congrFun h ⟨(U[u]!).toNat, by omega⟩
    simp only [rowP, Int.toNat_of_nonneg hx.1, if_pos hm] at this
    rw [getElem!_pos U u hu, List.Nodup.idxOf_getElem hU.1 u hu] at this
    exact (toL_inj (ha u hu).1 (ha u hu).2 (hb u hu).1 (hb u hu).2).1 this
  · intro h
    funext s
    simp only [rowP]
    split_ifs with hs
    · rw [h _ (List.idxOf_lt_length_iff.2 hs)]
    · rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma rowP_congr {a b : ℕ → ℤ} (h : ∀ u < U.length, a u = b u) : rowP (n := n) U a = rowP U b := by
  funext s; simp only [rowP]
  split_ifs with hs
  · rw [h _ (List.idxOf_lt_length_iff.2 hs)]
  · rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma rowP_zero : rowP (n := n) U (fun _ => 0) = 0 := by
  funext s; simp only [rowP]; split_ifs <;> rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma phC_eq {e : ℤ} (h0 : 0 ≤ e) (h3 : e ≤ 3) : Mach.B.phC e = Complex.I ^ e.toNat := by
  unfold Mach.B.phC
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with h | h | h | h <;> subst h <;> simp [pow_succ]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma phC_add {a : ℤ} (h0 : 0 ≤ a) (h3 : a ≤ 3) (b : ℕ) :
    Mach.B.phC ((a + b) % 4) = Mach.B.phC a * Complex.I ^ b := by
  rw [phC_eq h0 h3, phC_eq (Int.emod_nonneg _ (by norm_num)) (by omega), ← pow_add]
  have hI : Complex.I ^ 4 = 1 := by norm_num
  have : (a.toNat + b) = 4 * ((a.toNat + b) / 4) + ((a + b) % 4).toNat := by omega
  conv_rhs => rw [this, pow_add, pow_mul, hI, one_pow, one_mul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma bit_iff (x j : ℕ) : x / 2 ^ j % 2 = 1 ↔ x.testBit j = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
lemma dec_two_pow_add {l t v : ℕ} (ht : t < l) (hv : v < 2 ^ t) :
    dec l (2 ^ t + v) = insert ⟨t, ht⟩ (dec l v) ∧ (∀ j ∈ dec l v, (j : ℕ) < t) := by
  have hlt : ∀ j : ℕ, t ≤ j → v.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hj))
  have key : ∀ j : ℕ, (2 ^ t + v).testBit j = true ↔ (j = t ∨ v.testBit j = true) := by
    intro j
    rcases lt_trichotomy j t with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h]; simp [show j ≠ t by omega]
    · subst h; rw [Nat.testBit_two_pow_add_eq, hlt j le_rfl]; simp
    · have h1 : 2 ^ t + v < 2 ^ j := by
        have : 2 ^ (t + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow h1, hlt j h.le]; simp [show j ≠ t by omega]
  constructor
  · ext j
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, bit_iff, key]
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h
      · right; exact h
    · rintro (h | h)
      · left; rw [h]
      · right; exact h
  · intro j hj
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and, bit_iff] at hj
    by_contra h
    rw [hlt j (by omega)] at hj
    exact Bool.false_ne_true hj
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
lemma ordProd_insert_top (v : Finset (Fin l)) (t : Fin l) (hv : ∀ j ∈ v, j < t) :
    ordProd Qs (insert t v) = ordProd Qs v * pauliMatrix (Qs t) := by
  have htv : t ∉ v := fun h => lt_irrefl _ (hv t h)
  rw [ordProd_mul]
  have h1 : sgnv Qs v t = 1 := by
    unfold sgnv
    apply List.prod_eq_one
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [if_neg (fun h => lt_asymm hj (hv j h))]
  have h2 : symmDiff v {t} = insert t v := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · right; exact h
      · left; exact h
    · rintro (h | h)
      · right; exact ⟨h, by rw [h]; exact htv⟩
      · left; exact ⟨h, fun e => htv (e ▸ h)⟩
  rw [h1, h2, one_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
lemma dec_zero : dec l 0 = ∅ := by
  ext j; simp [dec]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
theorem ordProd_rows (hU : UOK U n) (lt : ℕ → ℕ → ℤ) (hlt : ∀ t < l, LOK (lt t) U.length)
    (lm ph : ℤ → ℤ → ℤ)
    (hlm : ∀ x y : ℤ, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 →
      lm x y = ((letterMul (toL x) (toL y) : ℕ) : ℤ) ∧ ph x y = (LindbladStructLearn.Mach.A1.phexp (toL x) (toL y) : ℤ))
    (hQ : ∀ t : Fin l, Qs t = rowP U (lt t)) :
    ∀ v : ℕ, v < 2 ^ l → LOK (Mach.B.Rv lm lt v) U.length ∧ 0 ≤ Mach.B.Ev lm ph lt U.length v ∧
      Mach.B.Ev lm ph lt U.length v ≤ 3 ∧
      ordProd Qs (dec l v) = Mach.B.phC (Mach.B.Ev lm ph lt U.length v) • pauliMatrix (rowP U (Mach.B.Rv lm lt v)) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  by_cases hv0 : v = 0
  · subst hv0
    have eR : Mach.B.Rv lm lt 0 = fun _ => 0 := by funext u; rw [Mach.B.Rv]; simp
    have eE : Mach.B.Ev lm ph lt U.length 0 = 0 := by rw [Mach.B.Ev]; simp
    refine ⟨by rw [eR]; intro u _; simp, by rw [eE], by rw [eE]; norm_num, ?_⟩
    rw [eR, eE, dec_zero, ordProd_empty, rowP_zero, pauliMatrix_zero]
    simp [Mach.B.phC]
  set t := Nat.log 2 v with ht
  set v' := v - 2 ^ t with hv'
  have h1 : 2 ^ t ≤ v := Nat.pow_log_le_self 2 hv0
  have h2 : v < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) v
  have htl : t < l := by
    by_contra h
    have : 2 ^ l ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hv'lt : v' < 2 ^ t := by rw [pow_succ] at h2; omega
  have hvv : v = 2 ^ t + v' := by omega
  have hv'v : v' < v := by have : 0 < 2 ^ t := by positivity
                           omega
  obtain ⟨iR, iE0, iE3, iO⟩ := ih v' hv'v (lt_trans hv'lt (Nat.pow_lt_pow_right (by norm_num) htl))
  have eR : Mach.B.Rv lm lt v = fun u => lm (Mach.B.Rv lm lt v' u) (lt t u) := by
    funext u; rw [Mach.B.Rv]; simp [hv0, ht, hv']
  have eE : Mach.B.Ev lm ph lt U.length v = (Mach.B.Ev lm ph lt U.length v' +
      ∑ u ∈ Finset.range U.length, ph (Mach.B.Rv lm lt v' u) (lt t u)) % 4 := by
    rw [Mach.B.Ev]; simp [hv0, ht, hv']
  have hlt' := hlt t htl
  have hL : ∀ u < U.length, lm (Mach.B.Rv lm lt v' u) (lt t u) =
      ((letterMul (toL (Mach.B.Rv lm lt v' u)) (toL (lt t u)) : ℕ) : ℤ) ∧
      ph (Mach.B.Rv lm lt v' u) (lt t u) = (LindbladStructLearn.Mach.A1.phexp (toL (Mach.B.Rv lm lt v' u)) (toL (lt t u)) : ℤ) :=
    fun u hu => hlm _ _ (iR u hu).1 (iR u hu).2 (hlt' u hu).1 (hlt' u hu).2
  have hsum : ∑ u ∈ Finset.range U.length, ph (Mach.B.Rv lm lt v' u) (lt t u) =
      ((∑ u ∈ Finset.range U.length, LindbladStructLearn.Mach.A1.phexp (toL (Mach.B.Rv lm lt v' u)) (toL (lt t u)) : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun u hu => (hL u (Finset.mem_range.1 hu)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [eR]; simp only
    rw [(hL u hu).1]
    have := (letterMul (toL (Mach.B.Rv lm lt v' u)) (toL (lt t u))).2
    omega
  · rw [eE]; exact Int.emod_nonneg _ (by norm_num)
  · rw [eE]; have := Int.emod_lt_of_pos (Mach.B.Ev lm ph lt U.length v' +
      ∑ u ∈ Finset.range U.length, ph (Mach.B.Rv lm lt v' u) (lt t u)) (by norm_num : (0 : ℤ) < 4)
    omega
  · obtain ⟨hd, hlt2⟩ := dec_two_pow_add htl hv'lt
    rw [hvv, hd, ordProd_insert_top Qs _ _ (fun j hj => hlt2 j hj), iO, hQ, smul_mul_assoc,
      pauliMatrix_mul, smul_smul, pauliPhase_rowP U hU, pauliProd_rowP, ← hvv, eE, hsum,
      phC_add iE0 iE3]
    congr 2
    rw [eR]
    apply rowP_congr
    intro u hu
    exact ((hL u hu).1).symm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
theorem ntr_ordProd_rows (hU : UOK U n) (lt : ℕ → ℕ → ℤ) (hlt : ∀ t < l, LOK (lt t) U.length)
    (lm ph : ℤ → ℤ → ℤ)
    (hlm : ∀ x y : ℤ, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 →
      lm x y = ((letterMul (toL x) (toL y) : ℕ) : ℤ) ∧ ph x y = (LindbladStructLearn.Mach.A1.phexp (toL x) (toL y) : ℤ))
    (hQ : ∀ t : Fin l, Qs t = rowP U (lt t)) (rt : ℕ → ℤ) (hrt : LOK rt U.length) (v : ℕ) (hv : v < 2 ^ l) :
    ntr (1 * ordProd Qs (dec l v)) = (if ∀ u < U.length, Mach.B.Rv lm lt v u = 0 then
      Mach.B.phC (Mach.B.Ev lm ph lt U.length v) else 0) ∧
    ntr (pauliMatrix (rowP U rt) * ordProd Qs (dec l v)) =
      (if ∀ u < U.length, Mach.B.Rv lm lt v u = rt u then Mach.B.phC (Mach.B.Ev lm ph lt U.length v) else 0) := by
  obtain ⟨hR, -, -, hO⟩ := ordProd_rows U Qs hU lt hlt lm ph hlm hQ v hv
  rw [hO, one_mul, ntr_smul, mul_smul_comm, ntr_smul, ntr_pauliMatrix, LindbladStructLearn.Supplement.H513.ntr_pauli_eq']
  constructor
  · have : rowP (n := n) U (Mach.B.Rv lm lt v) = 0 ↔ ∀ u < U.length, Mach.B.Rv lm lt v u = 0 := by
      rw [← rowP_zero U, rowP_eq_iff U hU _ _ hR (fun u _ => by simp)]
    by_cases h : ∀ u < U.length, Mach.B.Rv lm lt v u = 0
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun e => h (this.1 e)), if_neg h, mul_zero]
  · have : rowP (n := n) U rt = rowP U (Mach.B.Rv lm lt v) ↔ ∀ u < U.length, Mach.B.Rv lm lt v u = rt u := by
      rw [rowP_eq_iff U hU _ _ hrt hR]
      exact ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩
    by_cases h : ∀ u < U.length, Mach.B.Rv lm lt v u = rt u
    · rw [if_pos (this.2 h), if_pos h, mul_one]
    · rw [if_neg (fun e => h (this.1 e)), if_neg h, mul_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
lemma foldl_mul_if {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (c : α → ℝ) (r0 : ℝ) :
    L.foldl (fun r j => if p j then r * c j else r) r0 = r0 * (L.map (fun j => if p j then c j else 1)).prod := by
  induction L generalizing r0 with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih]; split_ifs <;> ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
theorem sgR_eq_sgnv (hU : UOK U n) (lt : ℕ → ℕ → ℤ) (hlt : ∀ t < l, LOK (lt t) U.length)
    (hQ : ∀ t : Fin l, Qs t = rowP U (lt t)) (w : ℕ) (i : Fin l) :
    (Mach.B.sgR (fun j => ((w / 2 ^ j % 2 : ℕ) : ℤ)) (fun j => Mach.B.csR (lt i) (lt j) U.length) i l : ℂ) =
      sgnv Qs (symmDiff (dec l w) {i}) i := by
  unfold Mach.B.sgR sgnv
  rw [foldl_mul_if, one_mul]
  push_cast
  have hr : List.range l = (List.finRange l).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro j h1 h2; simp
  rw [hr, List.filter_map, List.map_map, ← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_filter, List.mem_finRange, true_and, Function.comp_apply, decide_eq_true_eq] at hj
  have hmem : j ∈ symmDiff (dec l w) {i} ↔ 0 < ((w / 2 ^ (j : ℕ) % 2 : ℕ) : ℤ) := by
    have hji : j ≠ i := fun e => lt_irrefl _ (e ▸ hj)
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hji, false_and, or_false, not_false_eq_true,
      and_true, dec, Finset.mem_filter, Finset.mem_univ, true_and]
    have : w / 2 ^ (j : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  simp only [Function.comp_apply]
  have hz : ((w : ℤ) / 2 ^ (j : ℕ) % 2) = ((w / 2 ^ (j : ℕ) % 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [hz]
  by_cases h : 0 < ((w / 2 ^ (j : ℕ) % 2 : ℕ) : ℤ)
  · rw [if_pos h, if_pos (hmem.2 h), hQ i, hQ j, csign_rowP U hU _ _ (hlt i i.2) (hlt j j.2)]; rfl
  · rw [if_neg h, if_neg (fun e => h (hmem.1 e))]; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} (U : List ℤ)
variable {l : ℕ} (Qs : Fin l → Pauli n)
lemma enc_symmDiff {w : ℕ} (hw : w < 2 ^ l) (i : Fin l) :
    ((enc (symmDiff (dec l w) {i}) : ℕ) : ℤ) =
      if w / 2 ^ (i : ℕ) % 2 = 1 then (w : ℤ) - 2 ^ (i : ℕ) else (w : ℤ) + 2 ^ (i : ℕ) := by
  have hi : i ∈ dec l w ↔ w / 2 ^ (i : ℕ) % 2 = 1 := by simp [dec]
  by_cases h : w / 2 ^ (i : ℕ) % 2 = 1
  · rw [if_pos h]
    have hm : i ∈ dec l w := hi.2 h
    have e : symmDiff (dec l w) {i} = (dec l w).erase i := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2, h1⟩
        · exact absurd (h1 ▸ hm) h2
      · rintro ⟨h1, h2⟩; left; exact ⟨h2, h1⟩
    have := Finset.sum_erase_add (dec l w) (fun j : Fin l => 2 ^ (j : ℕ)) hm
    have h2 : ∑ x ∈ dec l w, 2 ^ (x : ℕ) = w := enc_dec hw
    rw [e]
    unfold enc
    rw [h2] at this
    have h3 : (∑ x ∈ (dec l w).erase i, 2 ^ (x : ℕ)) = w - 2 ^ (i : ℕ) := by omega
    rw [h3]; push_cast [Nat.cast_sub (show 2 ^ (i : ℕ) ≤ w by omega)]; ring
  · rw [if_neg h]
    have hm : i ∉ dec l w := fun e => h (hi.1 e)
    have e : symmDiff (dec l w) {i} = insert i (dec l w) := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; exact h1
        · left; exact h1
      · rintro (h1 | h1)
        · right; exact ⟨h1, h1 ▸ hm⟩
        · left; exact ⟨h1, fun e => hm (e ▸ h1)⟩
    rw [e]
    unfold enc
    rw [Finset.sum_insert hm, ← enc, enc_dec hw]
    push_cast; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_affine (c0 c1 : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => c0 i + w * c1 i) S = Aop Q c0 S + w • Aop Q c1 S := by
  unfold Aop
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_scale (c : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => w * c i) S = w • Aop Q c S := by
  have := Aop_affine Q 0 c w S
  simp only [Pi.zero_apply, zero_add] at this
  rw [this]; unfold Aop; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma ntrX_differentiable (X B C : Op (Qubits n)) :
    Differentiable ℂ (fun w : ℂ => ntr (X * NormedSpace.exp (B + w • C))) := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  let Lc := LinearMap.toContinuousLinearMap (ntrL X)
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => B + w • C) w := by fun_prop
  have h2 : DifferentiableAt ℂ NormedSpace.exp (B + w • C) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (B + w • C)).differentiableAt
  exact Lc.differentiableAt.comp w (h2.comp w h1)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Zf_affine_differentiable (c0 c1 : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Differentiable ℂ (fun w : ℂ => Zf Q (fun i => c0 i + w * c1 i) X S) := by
  unfold Zf
  simp_rw [Aop_affine]
  exact ntrX_differentiable X _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_ntr_exp (X A : Op (Qubits n)) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => ntr (X * NormedSpace.exp (w • A))) =
      fun w => ntr (X * A ^ j * NormedSpace.exp (w • A)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
    let Lc := LinearMap.toContinuousLinearMap (ntrL (X * A ^ j))
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A w)
    have h2 : HasDerivAt (fun u : ℂ => Lc (NormedSpace.exp (u • A))) (Lc (A * NormedSpace.exp (w • A))) w :=
      Lc.hasFDerivAt.comp_hasDerivAt w h
    have e : (fun w : ℂ => ntr (X * A ^ j * NormedSpace.exp (w • A))) =
        (fun w => Lc (NormedSpace.exp (w • A))) := rfl
    rw [e, h2.deriv]
    show ntr (X * A ^ j * (A * NormedSpace.exp (w • A))) = _
    rw [pow_succ]; simp only [mul_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_Zf_scale (c : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => Zf Q (fun i => w * c i) X S) 0 = ntr (X * Aop Q c S ^ j) := by
  unfold Zf
  simp_rw [Aop_scale]
  rw [iteratedDeriv_ntr_exp]
  simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_contDiff (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    ContDiff ℂ ⊤ (fun w : ℂ => Zf Q (fun i => w * z i) X S) := by
  have h := Zf_affine_differentiable Q 0 z X S
  simp only [Pi.zero_apply, zero_add] at h
  exact h.contDiff
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_zero (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Zf Q (fun i => (0 : ℂ) * z i) X S = ntr X := by
  unfold Zf Aop; simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_eq (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) (j : ℕ) :
    acoef P Q u S j = qcoef (fun i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix P * Aop Q u S ^ i))
      (fun i => ((i.factorial : ℂ))⁻¹ * ntr (1 * Aop Q u S ^ i)) j := by
  unfold acoef Eline
  rw [quot_coef _ _ (Zf_line_contDiff Q u _ S) (Zf_line_contDiff Q u _ S)
    (by rw [Zf_line_zero, ntr_one'])]
  congr 1
  · funext i; rw [iteratedDeriv_Zf_scale]
  · funext i; rw [iteratedDeriv_Zf_scale]
end LindbladStructLearn.Gibbs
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
theorem ncG_eq (c : ℕ → ℂ) (cF : Fin l → ℂ) (hc : ∀ i : Fin l, c i = cF i) (sg : ℕ → ℕ → ℝ)
    (τ : ℕ → ℕ → ℕ)
    (hsg : ∀ w < 2 ^ l, ∀ i : Fin l, (sg w i : ℂ) = sgnv Qs (symmDiff (dec l w) {i}) i)
    (hτ : ∀ w < 2 ^ l, ∀ i : Fin l, τ w i = enc (symmDiff (dec l w) {i}))
    (X : Op (Qubits n)) (T : ℕ → ℂ) (hT : ∀ v : ℕ, v < 2 ^ l → T v = ntr (X * ordProd Qs (dec l v))) (j : ℕ) :
    Mach.B.ncG l (2 ^ l) c sg τ T j =
      ((j.factorial : ℂ))⁻¹ * ntr (X * (∑ i ∈ Finset.univ, cF i • pauliMatrix (Qs i)) ^ j) := by
  have hk := kM_eq_kap Qs c cF hc sg τ hsg hτ
  rw [ntr_pow_kap, Mach.B.ncG, ← sum_range_pow_dec (fun V => kap Qs cF Finset.univ j V * ntr (X * ordProd Qs V))]
  rw [mul_comm]; push_cast
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv := Finset.mem_range.1 hv
  rw [hT v hv, hk j v hv]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
theorem mask_moebius (qs : List ℤ) (hnd : qs.Nodup) (hl : qs.length = l) (F : Finset ℤ → ℂ) :
    ∑ y ∈ Finset.range (2 ^ l), (Mach.B.sgnY l y : ℂ) *
        F ((dec l y).image (fun a : Fin l => qs[(a : ℕ)]'(by rw [hl]; exact a.2))) =
      Wt F qs.toFinset := by
  classical
  set g : Fin l → ℤ := fun a => qs[(a : ℕ)]'(by rw [hl]; exact a.2) with hg
  have ginj : Function.Injective g := by
    intro a b h
    have := (List.Nodup.getElem_inj_iff hnd).1 h
    exact Fin.ext this
  have gmem : ∀ a, g a ∈ qs := fun a => List.getElem_mem _
  have hX : ∀ x ∈ qs.toFinset, ∃ a, g a = x := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨i, by rw [← hl]; exact hi⟩, rfl⟩
  have hcardX : qs.toFinset.card = l := by rw [List.toFinset_card_of_nodup hnd, hl]
  unfold Wt
  refine Finset.sum_nbij' (fun y => (dec l y).image g) (fun Y => enc (Finset.univ.filter (fun a => g a ∈ Y)))
    ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [Finset.mem_powerset]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
    exact List.mem_toFinset.2 (gmem a)
  · intro Y _; simp only [Finset.mem_range]; exact enc_lt _
  · intro y hy
    have : Finset.univ.filter (fun a => g a ∈ (dec l y).image g) = dec l y := by
      ext a; simp [Finset.mem_image, ginj.eq_iff]
    show enc (Finset.univ.filter (fun a => g a ∈ (dec l y).image g)) = y
    rw [this, enc_dec (Finset.mem_range.1 hy)]
  · intro Y hY
    rw [Finset.mem_powerset] at hY
    show (dec l (enc (Finset.univ.filter (fun a => g a ∈ Y)))).image g = Y
    rw [dec_enc]
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      obtain ⟨a, rfl⟩ := hX x (hY hx)
      exact ⟨a, hx, rfl⟩
  · intro y hy
    congr 1
    have hc1 : (qs.toFinset \ (dec l y).image g).card = l - (dec l y).card := by
      rw [Finset.card_sdiff_of_subset, hcardX, Finset.card_image_of_injective _ ginj]
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      exact List.mem_toFinset.2 (gmem a)
    have hc2 : ((Finset.range l).filter (fun a => y / 2 ^ a % 2 = 0)).card = l - (dec l y).card := by
      have h1 : (dec l y).card = ((Finset.range l).filter (fun a => y / 2 ^ a % 2 = 1)).card := by
        refine Finset.card_bij (fun a _ => (a : ℕ)) ?_ ?_ ?_
        · intro a ha
          simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [ha, a.2]
        · intro a _ b _ h; exact Fin.ext h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_range] at hb
          exact ⟨⟨b, hb.1⟩, by simp [dec, hb.2], rfl⟩
      have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range l) (fun a => y / 2 ^ a % 2 = 1)
      have h3 : (Finset.range l).filter (fun a => ¬ y / 2 ^ a % 2 = 1) =
          (Finset.range l).filter (fun a => y / 2 ^ a % 2 = 0) := by
        ext a; simp only [Finset.mem_filter]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [h3, Finset.card_range] at h2
      omega
    rw [Mach.B.sgnY, hc2, ← hc1]; push_cast; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma foldl_insIf_props (xs L : List ℤ) (hL : L.Nodup) :
    (xs.foldl Mach.B.insIf L).Nodup ∧ (∀ x ∈ L, x ∈ xs.foldl Mach.B.insIf L) ∧
    (∀ x ∈ xs, x ∈ xs.foldl Mach.B.insIf L) ∧ (∀ x ∈ xs.foldl Mach.B.insIf L, x ∈ L ∨ x ∈ xs) := by
  induction xs generalizing L with
  | nil => simp [hL]
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have h1 : (Mach.B.insIf L a).Nodup ∧ (∀ x ∈ L, x ∈ Mach.B.insIf L a) ∧ a ∈ Mach.B.insIf L a ∧
        (∀ x ∈ Mach.B.insIf L a, x ∈ L ∨ x = a) := by
      unfold Mach.B.insIf
      split_ifs with h
      · exact ⟨hL, fun x hx => hx, h, fun x hx => Or.inl hx⟩
      · refine ⟨List.nodup_append.2 ⟨hL, List.nodup_singleton a, ?_⟩, fun x hx => List.mem_append_left _ hx,
          List.mem_append_right _ (List.mem_singleton_self a), fun x hx => ?_⟩
        · intro x hx y hy; rw [List.mem_singleton] at hy; rintro rfl; exact h (hy ▸ hx)
        · rcases List.mem_append.1 hx with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_singleton.1 h')
    obtain ⟨i1, i2, i3, i4⟩ := ih _ h1.1
    refine ⟨i1, fun x hx => i2 x (h1.2.1 x hx), fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact i2 _ h1.2.2.1
      · exact i3 x hx
    · rcases i4 x hx with h | h
      · rcases h1.2.2.2 x h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h' ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma foldl_sites_props (qs : List ℤ) (f : ℤ → List ℤ) (L : List ℤ) (hL : L.Nodup) :
    (qs.foldl (fun L q => (f q).foldl Mach.B.insIf L) L).Nodup ∧
    (∀ x ∈ L, x ∈ qs.foldl (fun L q => (f q).foldl Mach.B.insIf L) L) ∧
    (∀ q ∈ qs, ∀ x ∈ f q, x ∈ qs.foldl (fun L q => (f q).foldl Mach.B.insIf L) L) ∧
    (∀ x ∈ qs.foldl (fun L q => (f q).foldl Mach.B.insIf L) L, x ∈ L ∨ ∃ q ∈ qs, x ∈ f q) := by
  induction qs generalizing L with
  | nil => simp [hL]
  | cons a qs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := foldl_insIf_props (f a) L hL
    obtain ⟨i1, i2, i3, i4⟩ := ih _ h1
    refine ⟨i1, fun x hx => i2 x (h2 x hx), fun q hq x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact i2 x (h3 x hx)
      · exact i3 q hq x hx
    · rcases i4 x hx with h | ⟨q, hq, hxq⟩
      · rcases h4 x h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨a, List.mem_cons_self, h'⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma letAt_not_mem (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) (hs : s ∉ Mach.B.sitesL im q) : Mach.B.letAt im k q s = 0 := by
  unfold Mach.B.letAt
  have : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, im (q + 1 + r) ≠ s) →
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc = acc := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro acc h
      rw [List.foldl_cons, if_neg (h a List.mem_cons_self)]
      exact ih acc (fun r hr => h r (List.mem_cons_of_mem _ hr))
  apply this
  intro r hr he
  apply hs
  unfold Mach.B.sitesL
  exact List.mem_map.2 ⟨r, hr, he⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma letAt_range (im : ℤ → ℤ) (k : ℕ) (q s : ℤ)
    (h : ∀ r : ℤ, 0 ≤ r → r < im q → 0 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) :
    0 ≤ Mach.B.letAt im k q s ∧ Mach.B.letAt im k q s ≤ 3 := by
  unfold Mach.B.letAt
  have : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, 0 ≤ r ∧ r < im q) → 0 ≤ acc → acc ≤ 3 →
      0 ≤ L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ∧
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ≤ 3 := by
    intro L
    induction L with
    | nil => intro acc _ h0 h3; exact ⟨h0, h3⟩
    | cons a L ih =>
      intro acc hL h0 h3
      rw [List.foldl_cons]
      have ha := h a (hL a List.mem_cons_self).1 (hL a List.mem_cons_self).2
      split_ifs
      · exact ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) ha.1 ha.2
      · exact ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) h0 h3
  refine this _ 0 (fun r hr => ?_) le_rfl (by norm_num)
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma rowP_letAt (U : List ℤ) (im : ℤ → ℤ) (k : ℕ) (q : ℤ) (hq : ∀ x ∈ Mach.B.sitesL im q, x ∈ U) :
    rowP (n := n) U (fun u => Mach.B.letAt im k q (U[u]!)) = recP im k q := by
  funext s
  simp only [rowP, recP]
  split_ifs with hs
  · have hlt := List.idxOf_lt_length_iff.2 hs
    rw [getElem!_pos U _ hlt, List.getElem_idxOf hlt]
  · rw [letAt_not_mem im k q _ (fun h => hs (hq _ h))]; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tab_lm (im : ℤ → ℤ) (hT : Mach.A1.Tab im) : ∀ x y : ℤ, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 →
    Mach.B.lmT im x y = ((letterMul (toL x) (toL y) : ℕ) : ℤ) ∧
      Mach.B.phT im x y = (LindbladStructLearn.Mach.A1.phexp (toL x) (toL y) : ℤ) := by
  intro x y hx0 hx3 hy0 hy3
  have := hT (toL x) (toL y)
  rw [toL_val hx0 hx3, toL_val hy0 hy3] at this
  exact this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tauF_eq {l w : ℕ} (hw : w < 2 ^ l) (i : Fin l) : Mach.B.tauF w i = enc (symmDiff (dec l w) {i}) := by
  have := enc_symmDiff hw i
  unfold Mach.B.tauF
  split_ifs at this ⊢ with h
  · have hle : 2 ^ (i : ℕ) ≤ w := by
      by_contra hc; push_neg at hc; rw [Nat.div_eq_of_lt hc] at h; simp at h
    zify [hle]; push_cast at this ⊢; linarith
  · zify; push_cast at this ⊢; linarith
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
theorem leafVal_eq (im : ℤ → ℤ) (mem : ℤ → ℝ) (k l m : ℕ) (β : ℝ) (rA LC : ℤ)
    (hT : Mach.A1.Tab im) (hnd : (Mach.B.qsL im LC l).Nodup)
    (hsite : ∀ q ∈ rA :: Mach.B.qsL im LC l, ∀ x ∈ Mach.B.sitesL im q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: Mach.B.qsL im LC l, ∀ r : ℤ, 0 ≤ r → r < im q →
      0 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) :
    Mach.B.leafVal im mem k l m β rA LC =
      Wt (Tm (recP (n := n) im k rA) (recP im k) (Mach.B.zF mem k β) m) (Mach.B.qsL im LC l).toFinset := by
  set qs := Mach.B.qsL im LC l with hqs
  have hql : qs.length = l := by simp [hqs, Mach.B.qsL]
  obtain ⟨hUnd, -, hUsub, hUsrc⟩ := foldl_sites_props (rA :: qs) (Mach.B.sitesL im) [] List.nodup_nil
  set U := Mach.B.uniL im rA LC l with hUdef
  have hUe : U = (rA :: qs).foldl (fun L q => (Mach.B.sitesL im q).foldl Mach.B.insIf L) [] := rfl
  rw [← hUe] at hUnd hUsub hUsrc
  have hUOK : UOK U n := ⟨hUnd, fun x hx => by
    rcases hUsrc x hx with h | ⟨q, hq, hxq⟩
    · simp at h
    · exact hsite q hq x hxq⟩
  have hqmem : ∀ t < l, qs[t]! ∈ qs := fun t ht => by
    rw [getElem!_pos qs t (by omega)]; exact List.getElem_mem _
  set lt := Mach.B.ltF im k qs U with hltdef
  have hlt : ∀ t < l, LOK (lt t) U.length := fun t ht u _ =>
    letAt_range im k _ _ (hlet _ (List.mem_cons_of_mem _ (hqmem t ht)))
  set Qs : Fin l → Pauli n := fun t => recP im k (qs[(t : ℕ)]!) with hQsdef
  have hQ : ∀ t : Fin l, Qs t = rowP U (lt t) := fun t =>
    (rowP_letAt U im k _ (fun x hx => hUsub _ (List.mem_cons_of_mem _ (hqmem t t.2)) x hx)).symm
  set rt := Mach.B.rtF im k rA U with hrtdef
  have hrt : LOK rt U.length := fun u _ => letAt_range im k _ _ (hlet rA List.mem_cons_self)
  have hP : recP (n := n) im k rA = rowP U rt :=
    (rowP_letAt U im k rA (fun x hx => hUsub rA List.mem_cons_self x hx)).symm
  have hlm := tab_lm im hT
  have hT1 : ∀ v : ℕ, v < 2 ^ l → Mach.B.T1F im lt U.length v = ntr (1 * ordProd Qs (dec l v)) := fun v hv =>
    ((ntr_ordProd_rows U Qs hUOK lt hlt _ _ hlm hQ rt hrt v hv).1).symm
  have hTP : ∀ v : ℕ, v < 2 ^ l → Mach.B.TPF im lt rt U.length v =
      ntr (pauliMatrix (recP (n := n) im k rA) * ordProd Qs (dec l v)) := fun v hv => by
    rw [hP]; exact ((ntr_ordProd_rows U Qs hUOK lt hlt _ _ hlm hQ rt hrt v hv).2).symm
  have hsg : ∀ w < 2 ^ l, ∀ i : Fin l, ((Mach.B.sgF lt U.length l w i : ℝ) : ℂ) =
      sgnv Qs (symmDiff (dec l w) {i}) i := fun w _ i => sgR_eq_sgnv U Qs hUOK lt hlt hQ w i
  have hτ : ∀ w < 2 ^ l, ∀ i : Fin l, Mach.B.tauF w i = enc (symmDiff (dec l w) {i}) :=
    fun w hw i => tauF_eq hw i
  set g : Fin l → ℤ := fun a => qs[(a : ℕ)]'(by rw [hql]; exact a.2) with hg
  have ginj : Function.Injective g := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  have hgq : ∀ a : Fin l, qs[(a : ℕ)]! = g a := fun a => getElem!_pos qs a (by rw [hql]; exact a.2)
  set cF : ℕ → Fin l → ℂ := fun y i => if i ∈ dec l y then Mach.B.zF mem k β (qs[(i : ℕ)]!) else 0 with hcF
  have hc : ∀ y, ∀ i : Fin l, Mach.B.cY mem k β qs y i = cF y i := by
    intro y i; simp [Mach.B.cY, hcF, dec]
  have hAop : ∀ y, ∑ i ∈ Finset.univ, cF y i • pauliMatrix (Qs i) =
      Aop (recP (n := n) im k) (Mach.B.zF mem k β) ((dec l y).image g) := by
    intro y
    unfold Aop
    rw [Finset.sum_image (fun a _ b _ h => ginj h)]
    simp only [hcF, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQsdef]; simp only [hgq]
  unfold Mach.B.leafVal
  rw [← mask_moebius qs hnd hql (Tm (recP (n := n) im k rA) (recP im k) (Mach.B.zF mem k β) m)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold Tm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [acoef_eq]
  congr 1
  · funext i
    rw [ncG_eq Qs _ (cF y) (hc y) _ _ hsg hτ _ _ hTP i, hAop y]
  · funext i
    rw [ncG_eq Qs _ (cF y) (hc y) _ _ hsg hτ _ _ hT1 i, hAop y]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Aop_congr' {Q Q' : ι → Pauli n} {z z' : ι → ℂ} {S : Finset ι} (h : ∀ i ∈ S, Q i = Q' i ∧ z i = z' i) :
    Aop Q z S = Aop Q' z' S := by
  unfold Aop; exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Tm_congr' (P : Pauli n) {Q Q' : ι → Pauli n} {z z' : ι → ℂ} (m : ℕ) {S : Finset ι}
    (h : ∀ i ∈ S, Q i = Q' i ∧ z i = z' i) : Tm P Q z m S = Tm P Q' z' m S := by
  unfold Tm acoef
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext w
  unfold Eline Zf
  rw [Aop_congr' (Q' := Q') (z' := fun i => w * z' i) (fun i hi => ⟨(h i hi).1, by rw [(h i hi).2]⟩)]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Wt_Tm_congr (P : Pauli n) {Q Q' : ι → Pauli n} {z z' : ι → ℂ} (m : ℕ) {X : Finset ι}
    (h : ∀ i ∈ X, Q i = Q' i ∧ z i = z' i) : Wt (Tm P Q z m) X = Wt (Tm P Q' z' m) X := by
  unfold Wt
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [Tm_congr' P m (fun i hi => h i (Finset.mem_powerset.1 hY hi))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma recP_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : recP (n := n) im k q = recP im' k q := by
  funext s; unfold recP; rw [Mach.B.letAt_congr _ h hq]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma sitesL_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : Mach.B.sitesL im q = Mach.B.sitesL im' q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [Mach.B.sitesL_eq, Mach.B.sitesL_eq, ← h q (by omega)]
  refine List.map_congr_left fun r hr => ?_
  have := List.mem_range.1 hr
  exact h _ (by omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
theorem leaf_congr (im0 im1 : ℤ → ℤ) (mem0 mem1 : ℤ → ℝ) (k m : ℕ) (β : ℝ) (rA LCb W : ℤ) (Ct : List ℤ)
    (h1 : ∀ a < LCb, im1 a = im0 a) (hm1 : ∀ a < W, mem1 a = mem0 a)
    (hbuf : ∀ i < Ct.length, im1 (LCb + i) = Ct[i]!)
    (hT : Mach.A1.Tab im0) (h36 : 36 ≤ LCb) (hnd : Ct.Nodup) (h0 : (0 : ℤ) ∉ Ct)
    (hrec : ∀ q ∈ rA :: Ct, Mach.B.RecBelow im0 k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: Ct, ∀ x ∈ Mach.B.sitesL im0 q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: Ct, ∀ r : ℤ, 0 ≤ r → r < im0 q →
      1 ≤ im0 (q + 1 + k + r) ∧ im0 (q + 1 + k + r) ≤ 3) :
    Mach.B.leafVal im1 mem1 k Ct.length m β rA LCb =
      Wt (Tm (recP (n := n) im0 k rA) (recP im0 k) (Mach.B.zF mem0 k β) m) ((0 :: Ct).toFinset.erase 0) := by
  have h1' : ∀ a < LCb, im0 a = im1 a := fun a ha => (h1 a ha).symm
  have hq : Mach.B.qsL im1 LCb Ct.length = Ct := by
    rw [Mach.B.qsL_eq]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [hbuf i hi2, getElem!_pos Ct i hi2]
  have hrec1 : ∀ q ∈ rA :: Ct, Mach.B.RecBelow im1 k q LCb := fun q hqm =>
    Mach.B.RecBelow_congr h1' (hrec q hqm).1
  rw [leafVal_eq im1 mem1 k Ct.length m β rA LCb ?_ ?_ ?_ ?_, hq]
  · have hfs : (0 :: Ct).toFinset.erase 0 = Ct.toFinset := by
      rw [List.toFinset_cons, Finset.erase_insert (by simpa using h0)]
    rw [hfs, recP_congr h1 (hrec1 rA List.mem_cons_self)]
    refine Wt_Tm_congr _ m fun q hqm => ⟨?_, ?_⟩
    · exact recP_congr h1 (hrec1 q (List.mem_cons_of_mem _ (List.mem_toFinset.1 hqm)))
    · have hw := (hrec q (List.mem_cons_of_mem _ (List.mem_toFinset.1 hqm))).2
      unfold Mach.B.zF; rw [hm1 _ (by omega), hm1 _ (by omega)]
  · intro x y
    have := hT x y
    rw [h1 _ (by omega), h1 _ (by omega)]; exact this
  · rw [hq]; exact hnd
  · rw [hq]; intro q hqm x hx
    rw [← sitesL_congr h1' (hrec q hqm).1] at hx
    exact hsite q hqm x hx
  · rw [hq]; intro q hqm r hr0 hr
    obtain ⟨b1, b2, b3, b4⟩ := (hrec q hqm).1
    rw [h1 q (by omega)] at hr
    have := hlet q hqm r hr0 hr
    rw [h1 _ (by omega)]; omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append {Q R : MState → Prop} {c1 c2 : ℕ} :
    ∀ (l1 l2 : List Stmt2) (s : MState), l1 ≠ [] → l2 ≠ [] → Runs (sq l1) s R c1 →
      (∀ s', R s' → Runs (sq l2) s' Q c2) → Runs (sq (l1 ++ l2)) s Q (c1 + c2) := by
  intro l1
  induction l1 generalizing c1 with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro l2 s _ h2 ha hb
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact Runs.seq ha hb
    | cons b t' =>
      obtain ⟨s', m, he, hm, hR⟩ := ha
      cases he with
      | seq he1 he2 =>
        rename_i s1 m1 m2
        obtain ⟨s'', m', he', hm', hQ⟩ := ih (c1 := m2) l2 s1 (List.cons_ne_nil _ _) h2 ⟨s', m2, he2, le_rfl, hR⟩ hb
        exact ⟨s'', m1 + m', Exec2.seq he1 he', by omega, hQ⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Tab_congr {im im' : ℤ → ℤ} (h : ∀ a < 36, im' a = im a) (hT : LindbladStructLearn.Mach.A1.Tab im) :
    LindbladStructLearn.Mach.A1.Tab im' := by
  intro x y
  have := x.isLt; have := y.isLt
  rw [h _ (by omega), h _ (by omega)]; exact hT x y
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RecBelow_mono {im : ℤ → ℤ} {k : ℕ} {q W W' : ℤ} (h : RecBelow im k q W) (hW : W ≤ W') :
    RecBelow im k q W' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h2, h3, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cpx_add (a b c d : ℝ) : cpx (a + c) (b + d) = cpx a b + cpx c d := by
  apply Complex.ext <;> simp [cpx]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPYb_noLoop : CPYb.NoLoop := by simp [CPYb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPYb_steps (y : MState) : CPYb.steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [CPYb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPYb_fin (y : MState) :
    let u := CPYb.fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 748) (y.intMem (y.core.ptrs 747)) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧ u.durations = y.durations ∧
    (∀ q, q ≠ 715 → q ≠ 747 → q ≠ 748 → q ≠ 749 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 747 = y.core.ptrs 747 + 1 ∧ u.core.ptrs 748 = y.core.ptrs 748 + 1 ∧
    u.core.ptrs 749 = y.core.ptrs 749 + 1 := by
  intro u
  have E : u = CPYb.fin y := rfl
  simp only [CPYb, sq, Stmt2.fin, ild, ist, pin] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨?_, rfl, rfl, rfl, rfl, fun q a b c d => ?_, ?_, ?_, ?_⟩
  · funext a; simp [Function.update_apply]
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CPY_run (t : MState) (l : ℕ) (src dst : ℤ) (h741 : t.core.ptrs 741 = l + 1) (h749 : t.core.ptrs 749 = 1)
    (h747 : t.core.ptrs 747 = src) (h748 : t.core.ptrs 748 = dst) (hok : src + l ≤ dst ∨ dst + l ≤ src) :
    Runs (.loop 741 749 CPYb) t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
      u.output = t.output ∧ u.durations = t.durations ∧
      (∀ q, q ≠ 715 → q ≠ 747 → q ≠ 748 → q ≠ 749 → u.core.ptrs q = t.core.ptrs q) ∧
      ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + l then t.intMem (src + (a - dst)) else t.intMem a)
      (l * (5 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun i u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
    u.output = t.output ∧ u.durations = t.durations ∧
    (∀ q, q ≠ 715 → q ≠ 747 → q ≠ 748 → q ≠ 749 → u.core.ptrs q = t.core.ptrs q) ∧ u.core.ptrs 749 = 1 + i ∧
    u.core.ptrs 747 = src + i ∧ u.core.ptrs 748 = dst + i ∧
    ∀ a, u.intMem a = if dst ≤ a ∧ a < dst + i then t.intMem (src + (a - dst)) else t.intMem a
  have h0 : Inv 0 t := ⟨rfl, rfl, rfl, rfl, fun q _ _ _ _ => rfl, by rw [h749]; simp, by rw [h747]; simp,
    by rw [h748]; simp, fun a => by simp⟩
  refine (Runs.loop (x := 741) (y := 749) (b := CPYb) Inv l 5 (fun i hi u hu => ⟨?_, ?_⟩) (fun u hu => ?_) t h0).mono
    (fun u hu => ?_) le_rfl
  · rw [hu.2.2.2.2.1 741 (by decide) (by decide) (by decide) (by decide), h741, hu.2.2.2.2.2.1]; push_cast; omega
  · obtain ⟨um, ur, uo, ud, up, u749, u747, u748, ui⟩ := hu
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := CPYb_fin (tick u)
    refine Runs.of_fin CPYb_noLoop ?_ (CPYb_steps _)
    refine ⟨by rw [tick_mem, e2, tick_mem, um], by rw [tick_regs, e3, tick_regs, ur],
      by rw [tick_output, e4, tick_output, uo], by rw [tick_durations, e5, tick_durations, ud],
      fun q q1 q2 q3 q4 => by rw [tick_ptrs, e6 q q1 q2 q3 q4, tick_ptrs, up q q1 q2 q3 q4],
      by rw [tick_ptrs, e9, tick_ptrs, u749]; push_cast; ring,
      by rw [tick_ptrs, e7, tick_ptrs, u747]; push_cast; ring,
      by rw [tick_ptrs, e8, tick_ptrs, u748]; push_cast; ring, fun a => ?_⟩
    rw [tick_intMem, e1]
    simp only [tick_ptrs, tick_intMem, u747, u748, Function.update_apply, ui]
    have hrd : ¬ (dst ≤ src + i ∧ src + i < dst + i) := by omega
    rw [if_neg hrd]
    by_cases ha : a = dst + i
    · rw [if_pos ha, if_pos (by push_cast; omega)]; congr 1; omega
    · rw [if_neg ha]
      by_cases h1 : dst ≤ a ∧ a < dst + i
      · rw [if_pos h1, if_pos (by push_cast; omega)]
      · rw [if_neg h1, if_neg (by push_cast; omega)]
  · rw [hu.2.2.2.2.1 741 (by decide) (by decide) (by decide) (by decide), h741, hu.2.2.2.2.2.1]; push_cast; omega
  · obtain ⟨sT, ⟨um, ur, uo, ud, up, -, -, -, ui⟩, rfl⟩ := hu
    exact ⟨um, ur, uo, ud, fun q q1 q2 q3 q4 => by rw [tick_ptrs, up q q1 q2 q3 q4],
      fun a => by rw [tick_intMem, ui]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB1_noLoop : (sq LB1).NoLoop := by simp [LB1, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB1_steps (y : MState) : (sq LB1).steps y ≤ 4 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [LB1, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB1_fin (y : MState) :
    let u := (sq LB1).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 747 → q ≠ 748 → q ≠ 749 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 747 = y.core.ptrs 740 + 1 ∧ u.core.ptrs 748 = y.core.ptrs 707 ∧ u.core.ptrs 749 = 1 := by
  intro u
  have E : u = (sq LB1).fin y := rfl
  simp only [LB1, sq, Stmt2.fin, pcp, pin, ps] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c => ?_, ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB2_noLoop : (sq LB2).NoLoop := by simp [LB2, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB2_steps (y : MState) : (sq LB2).steps y ≤ 5 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [LB2, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB2_fin (y : MState) :
    let u := (sq LB2).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 600 → q ≠ 601 → q ≠ 602 → q ≠ 603 → q ≠ 502 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 601 = y.core.ptrs 741 - y.core.ptrs 11 ∧ u.core.ptrs 600 = y.core.ptrs 707 ∧
    u.core.ptrs 602 = y.core.ptrs 700 ∧ u.core.ptrs 603 = y.core.ptrs 706 ∧ u.core.ptrs 502 = y.core.ptrs 703 := by
  intro u
  have E : u = (sq LB2).fin y := rfl
  simp only [LB2, sq, Stmt2.fin, pcp, psb] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB3_noLoop : (sq LB3).NoLoop := by simp [LB3, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB3_steps (y : MState) : (sq LB3).steps y ≤ 2 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [LB3, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LB3_fin (y : MState) :
    let u := (sq LB3).fin y
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.ptrs = y.core.ptrs ∧ u.output = y.output ∧
    u.durations = y.durations ∧ (∀ q, q ≠ 700 → q ≠ 701 → u.core.regs q = y.core.regs q) ∧
    u.core.regs 700 = y.core.regs 700 + y.core.regs 602 ∧ u.core.regs 701 = y.core.regs 701 + y.core.regs 603 := by
  intro u
  have E : u = (sq LB3).fin y := rfl
  simp only [LB3, sq, Stmt2.fin, rad] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b => ?_, ?_, ?_⟩
  all_goals simp [Function.update_apply, *]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma n700 : (700 : ℕ) ∉ LEAFr := by
  simp [LEAFr, MOBr, TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma n701 : (701 : ℕ) ∉ LEAFr := by
  simp [LEAFr, MOBr, TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
set_option maxHeartbeats 4000000 in
theorem LEAFC_run {n : ℕ} (y : MState) (k m : ℕ) (fr rA LCb W : ℤ) (β : ℝ) (Ct : List ℤ)
    (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = Ct.length + 1)
    (h707 : y.core.ptrs 707 = LCb) (h700 : y.core.ptrs 700 = rA) (h706 : y.core.ptrs 706 = W)
    (h703 : y.core.ptrs 703 = m)
    (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) (h18 : y.core.ptrs 18 = 3 * k + 3)
    (h45 : y.core.ptrs 45 = 2) (h46 : y.core.ptrs 46 = k) (h47 : y.core.ptrs 47 = 4)
    (h600r : y.core.regs 600 = β)
    (hC : ∀ i < Ct.length, y.intMem (fr + 3 + 1 + i) = Ct[i]!)
    (hlay : 36 ≤ LCb ∧ LCb + Ct.length ≤ W ∧ W + LEAFi k Ct.length ≤ fr)
    (hi0 : ∀ a < LCb, y.intMem a = im0 a) (hm0 : ∀ a < W, y.core.mem a = mem0 a)
    (hT : LindbladStructLearn.Mach.A1.Tab im0) (hnd : Ct.Nodup) (h0 : (0 : ℤ) ∉ Ct)
    (hrec : ∀ q ∈ rA :: Ct, RecBelow im0 k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: Ct, ∀ x ∈ sitesL im0 q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: Ct, ∀ r : ℤ, 0 ≤ r → r < im0 q →
      1 ≤ im0 (q + 1 + k + r) ∧ im0 (q + 1 + k + r) ≤ 3) :
    Runs LEAFC y (fun u => u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ LCp → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ LEAFr → q ≠ 700 → q ≠ 701 → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < LCb ∨ W + LEAFi k Ct.length ≤ a) → u.intMem a = y.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm Ct.length m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) = cpx (y.core.regs 700) (y.core.regs 701) +
        LindbladStructLearn.Gibbs.Wt (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) im0 k rA)
          (LindbladStructLearn.Gibbs.recP im0 k) (zF mem0 k β) m) ((0 :: Ct).toFinset.erase 0))
      (LEAFcost k Ct.length m + 7 * Ct.length + 12) := by
  obtain ⟨h36, hLW, hWf⟩ := hlay
  have hLi0 : (0 : ℤ) ≤ LEAFi k Ct.length := by positivity
  have hl : LEAFC = sq (LB1 ++ ([.loop 741 749 CPYb] ++ (LB2 ++ ([LEAF2] ++ LB3)))) := rfl
  rw [hl]
  refine Runs.mono (c := 4 + ((Ct.length * (5 + 2) + 1) + (5 + (LEAFcost k Ct.length m + 2)))) ?_
    (fun _ h => h) (by omega)
  
  refine Runs.sq_append LB1 _ y (by simp [LB1]) (by simp)
    (Runs.of_fin LB1_noLoop (Q := fun u => u = (sq LB1).fin y) rfl (LB1_steps y)) (fun z1 hz1 => ?_)
  obtain ⟨e1i, e1m, e1r, e1o, e1d, e1p, e1747, e1748, e1749⟩ := LB1_fin y
  rw [← hz1] at e1i e1m e1r e1o e1d e1p e1747 e1748 e1749
  rw [h740] at e1747
  rw [h707] at e1748
  clear hz1
  
  refine Runs.sq_append [.loop 741 749 CPYb] _ z1 (by simp) (by simp)
    (CPY_run z1 Ct.length (fr + 3 + 1) LCb (by rw [e1p 741 (by decide) (by decide) (by decide), h741]) e1749
      e1747 e1748 (Or.inr (by omega))) (fun z2 hz2 => ?_)
  obtain ⟨z2m, z2r, z2o, z2d, z2p, z2i⟩ := hz2
  
  refine Runs.sq_append LB2 _ z2 (by simp [LB2]) (by simp)
    (Runs.of_fin LB2_noLoop (Q := fun u => u = (sq LB2).fin z2) rfl (LB2_steps z2)) (fun z3 hz3 => ?_)
  obtain ⟨e3i, e3m, e3r, e3o, e3d, e3p, e3601, e3600, e3602, e3603, e3502⟩ := LB2_fin z2
  rw [← hz3] at e3i e3m e3r e3o e3d e3p e3601 e3600 e3602 e3603 e3502
  clear hz3
  
  have P3 : ∀ q, q ≠ 600 → q ≠ 601 → q ≠ 602 → q ≠ 603 → q ≠ 502 → q ≠ 715 → q ≠ 747 → q ≠ 748 → q ≠ 749 →
      z3.core.ptrs q = y.core.ptrs q := fun q a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    rw [e3p q a1 a2 a3 a4 a5, z2p q a6 a7 a8 a9, e1p q a7 a8 a9]
  have I3 : ∀ a, (a < LCb ∨ LCb + Ct.length ≤ a) → z3.intMem a = y.intMem a := by
    intro a ha
    rw [e3i, z2i, if_neg (by omega), e1i]
  have I3b : ∀ i < Ct.length, z3.intMem (LCb + i) = Ct[i]! := by
    intro i hi
    rw [e3i, z2i, if_pos (by omega), e1i, ← hC i hi]; congr 1; ring
  have I3l : ∀ a < LCb, z3.intMem a = im0 a := fun a ha => by rw [I3 a (Or.inl ha), hi0 a ha]
  have hq3 : qsL z3.intMem LCb Ct.length = Ct := by
    rw [qsL_eq]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [I3b i hi2, getElem!_pos Ct i hi2]
  have hR3 : ∀ q ∈ rA :: Ct, RecBelow z3.intMem k q W := fun q hq =>
    RecBelow_mono (RecBelow_congr (fun a ha => (I3l a ha).symm) (hrec q hq).1) (by omega)
  
  have hL := LEAF_run z3 k Ct.length m LCb rA W β
    (by rw [e3600, z2p 707 (by decide) (by decide) (by decide) (by decide), e1p 707 (by decide) (by decide) (by decide), h707])
    (by rw [e3601, z2p 741 (by decide) (by decide) (by decide) (by decide), e1p 741 (by decide) (by decide) (by decide),
      z2p 11 (by decide) (by decide) (by decide) (by decide), e1p 11 (by decide) (by decide) (by decide), h741, h11]; ring)
    (by rw [e3602, z2p 700 (by decide) (by decide) (by decide) (by decide), e1p 700 (by decide) (by decide) (by decide), h700])
    (by rw [e3603, z2p 706 (by decide) (by decide) (by decide) (by decide), e1p 706 (by decide) (by decide) (by decide), h706])
    (by rw [e3502, z2p 703 (by decide) (by decide) (by decide) (by decide), e1p 703 (by decide) (by decide) (by decide), h703])
    (by rw [P3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10])
    (by rw [P3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11])
    (by rw [P3 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h18])
    (by rw [P3 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h45])
    (by rw [P3 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h46])
    (by rw [P3 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h47])
    (by rw [e3r, z2r, e1r, h600r])
    (Tab_congr (fun a ha => I3l a (by omega)) hT) (by omega) ⟨by omega, hLW⟩
    (hR3 rA List.mem_cons_self)
    (by rw [hq3]; exact fun q hq => hR3 q (List.mem_cons_of_mem _ hq))
    (by
      rw [hq3]
      intro q hq r hr0 hr1
      obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hrec q hq
      have e0 := I3l q (by omega)
      rw [e0] at hr1
      have e1 := I3l (q + 1 + k + r) (by omega)
      rw [e1]
      have := hlet q hq r hr0 hr1
      omega)
    (by rw [hq3]; exact fun q hq => (hrec q (List.mem_cons_of_mem _ hq)).2)
  refine Runs.sq_append [LEAF2] _ z3 (by simp) (by simp [LB3]) hL (fun z4 hz4 => ?_)
  obtain ⟨z4o, z4d, z4p, z4r, z4i, z4m, z4v⟩ := hz4
  
  refine Runs.of_fin LB3_noLoop ?_ (LB3_steps z4)
  obtain ⟨e5i, e5m, e5p, e5o, e5d, e5r, e5700, e5701⟩ := LB3_fin z4
  have hval := LindbladStructLearn.Gibbs.leaf_congr (n := n) im0 z3.intMem mem0 z3.core.mem k m β rA LCb W Ct
    I3l (fun a ha => by rw [e3m, z2m, e1m, hm0 a ha]) I3b hT h36 hnd h0 hrec hsite hlet
  have hr700 : z4.core.regs 700 = y.core.regs 700 := by rw [z4r 700 n700, e3r, z2r, e1r]
  have hr701 : z4.core.regs 701 = y.core.regs 701 := by rw [z4r 701 n701, e3r, z2r, e1r]
  refine ⟨by rw [e5o, z4o, e3o, z2o, e1o], by rw [e5d, z4d, e3d, z2d, e1d], fun q hq => ?_, fun q hq h1 h2 => ?_,
    fun a ha => ?_, fun a ha => ?_, ?_⟩
  · simp only [LCp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨hq0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hq
    rw [e5p, z4p q hq0, P3 q a2 a3 a4 a5 a1 a6 a7 a8 a9]
  · rw [e5r q h1 h2, z4r q hq, e3r, z2r, e1r]
  · rw [e5i, z4i a (by rcases ha with h | h <;> [left; right] <;> omega), I3 a (by omega)]
  · rw [e5m, z4m a ha, e3m, z2m, e1m]
  · rw [e5700, e5701, cpx_add, hr700, hr701, z4v, hval]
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
    ∀ {n : ℕ} (y : MState) (k m : ℕ) (fr rA LCb W : ℤ) (β : ℝ) (Ct : List ℤ)
    (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (h740 : y.core.ptrs 740 = fr + 3) (h741 : y.core.ptrs 741 = Ct.length + 1)
    (h707 : y.core.ptrs 707 = LCb) (h700 : y.core.ptrs 700 = rA) (h706 : y.core.ptrs 706 = W)
    (h703 : y.core.ptrs 703 = m)
    (h10 : y.core.ptrs 10 = 0) (h11 : y.core.ptrs 11 = 1) (h18 : y.core.ptrs 18 = 3 * k + 3)
    (h45 : y.core.ptrs 45 = 2) (h46 : y.core.ptrs 46 = k) (h47 : y.core.ptrs 47 = 4)
    (h600r : y.core.regs 600 = β)
    (hC : ∀ i < Ct.length, y.intMem (fr + 3 + 1 + i) = Ct[i]!)
    (hlay : 36 ≤ LCb ∧ LCb + Ct.length ≤ W ∧ W + LEAFi k Ct.length ≤ fr)
    (hi0 : ∀ a < LCb, y.intMem a = im0 a) (hm0 : ∀ a < W, y.core.mem a = mem0 a)
    (hT : LindbladStructLearn.Mach.A1.Tab im0) (hnd : Ct.Nodup) (h0 : (0 : ℤ) ∉ Ct)
    (hrec : ∀ q ∈ rA :: Ct, RecBelow im0 k q LCb ∧ q + 3 * k + 2 < W)
    (hsite : ∀ q ∈ rA :: Ct, ∀ x ∈ sitesL im0 q, 0 ≤ x ∧ x < n)
    (hlet : ∀ q ∈ rA :: Ct, ∀ r : ℤ, 0 ≤ r → r < im0 q →
      1 ≤ im0 (q + 1 + k + r) ∧ im0 (q + 1 + k + r) ≤ 3),
    Runs LEAFC y (fun u => u.output = y.output ∧ u.durations = y.durations ∧
      (∀ q, q ∉ LCp → u.core.ptrs q = y.core.ptrs q) ∧
      (∀ q, q ∉ LEAFr → q ≠ 700 → q ≠ 701 → u.core.regs q = y.core.regs q) ∧
      (∀ a, (a < LCb ∨ W + LEAFi k Ct.length ≤ a) → u.intMem a = y.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm Ct.length m ≤ a) → u.core.mem a = y.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) = cpx (y.core.regs 700) (y.core.regs 701) +
        LindbladStructLearn.Gibbs.Wt (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) im0 k rA)
          (LindbladStructLearn.Gibbs.recP im0 k) (zF mem0 k β) m) ((0 :: Ct).toFinset.erase 0))
      (LEAFcost k Ct.length m + 7 * Ct.length + 12) :=
  @LindbladStructLearn.Mach.B.LEAFC_run
end LindbladStructLearn.Mach.B
