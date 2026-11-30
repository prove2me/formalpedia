-- Prove2me | solution 1 for LindbladStructLearn.Urs.cor53K
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:22.364944+00:00
-- url     : https://prove2.me/submissions/09d85d12-5c1e-4fbc-8d5c-ef03ac63140a

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_2f.hex_f8.Thm_LindbladStructLearn_Urs_Ef_split
import Theorems.hex_bc.hex_f3.Thm_LindbladStructLearn_Urs_Wt_Kf_split
import Theorems.hex_94.hex_75.Thm_LindbladStructLearn_Urs_anch_marked_le
import Theorems.hex_00.hex_71.Thm_LindbladStructLearn_Urs_Wt_Kf_diff
import Theorems.hex_ba.hex_4d.Thm_LindbladStructLearn_Urs_Kf_single

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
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
lemma tens_conjTranspose {n : ℕ} (a : Fin n → Op Bool) :
    (tens a)ᴴ = tens (fun i => (a i)ᴴ) := by
  ext x y
  simp [tens, Matrix.conjTranspose_apply]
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
lemma onePauli_conjTranspose (a : Fin 4) : (onePauli a)ᴴ = onePauli a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;> simp [onePauli, Matrix.conjTranspose_apply]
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
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma twirl (M : Op Bool) :
    ∑ r : Fin 4, onePauli r * M * onePauli r = (2 * M.trace) • (1 : Op Bool) := by
  ext x y
  simp only [Fin.sum_univ_four, Matrix.add_apply]
  cases x <;> cases y <;>
    simp [onePauli, Matrix.mul_apply, Matrix.trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma single_avg (a b c d : Fin 4) :
    (∑ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace / 2) / 4 =
      if a = c ∧ b = d then 1 else 0 := by
  have key : ∀ r : Fin 4, ((onePauli a * onePauli r * onePauli b)ᴴ *
        (onePauli c * onePauli r * onePauli d)).trace =
      (onePauli r * (onePauli a * onePauli c) * onePauli r * (onePauli d * onePauli b)).trace := by
    intro r
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, onePauli_conjTranspose,
      onePauli_conjTranspose, onePauli_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (onePauli b)]
    simp only [Matrix.mul_assoc]
  simp_rw [key]
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.sum_mul, twirl]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_onePauli_mul, trace_onePauli_mul]
  by_cases h1 : a = c <;> by_cases h2 : b = d
  · subst h1; subst h2; simp; norm_num
  · have h2' : ¬ d = b := fun h => h2 h.symm
    simp [h1, h2, h2']
  · simp [h1, h2]
  · simp [h1, h2]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma paulisOn_eq_piFinset {n : ℕ} (S : Finset (Fin n)) :
    paulisOn S = Fintype.piFinset (fun i => if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) := by
  ext R
  rw [paulisOn, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, support, Finset.subset_iff, Finset.mem_filter]
  constructor
  · intro h i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false, Finset.mem_singleton]
      by_contra hR
      exact hi (h hR)
  · intro h i hi
    by_contra hiS
    have := h i
    simp [hiS] at this
    exact hi this
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliAvg_prod {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin 4 → ℂ) :
    pauliAvg S (fun R => ∏ i, f i (R i)) =
      ∏ i, (if i ∈ S then (∑ r, f i r) / 4 else f i 0) := by
  rw [pauliAvg, paulisOn_eq_piFinset, ← Finset.prod_univ_sum]
  have h4 : (4 : ℂ) ^ S.card = ∏ i, (if i ∈ S then (4 : ℂ) else 1) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h4, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S <;> simp [hi]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
theorem lemma_2_8_aux {n : ℕ} (P1 P2 Q1 Q2 : Pauli n) (S : Finset (Fin n))
    (hS : pairSupport (P1, P2) ⊆ S) :
    pauliAvg S (fun R => ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R))) =
      if restrict S Q1 = P1 ∧ restrict S Q2 = P2 ∧ restrict Sᶜ Q1 = restrict Sᶜ Q2 then 1 else 0 := by
  have hP : ∀ i, i ∉ S → P1 i = 0 ∧ P2 i = 0 := by
    intro i hi
    constructor
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
    · by_contra h
      exact hi (hS (by simp [pairSupport, support, h]))
  have hexpr : ∀ R : Pauli n, ntr ((chi P1 P2 (pauliMatrix R))ᴴ * chi Q1 Q2 (pauliMatrix R)) =
      ∏ i, ((onePauli (P1 i) * onePauli (R i) * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli (R i) * onePauli (Q2 i))).trace / 2 := by
    intro R
    simp only [chi, pauliMatrix_eq_tens, tens_mul, tens_conjTranspose, ntr_tens]
  simp_rw [hexpr]
  rw [pauliAvg_prod S (fun i r => ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2)]
  have hfac : ∀ i, (if i ∈ S then (∑ r, ((onePauli (P1 i) * onePauli r * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli r * onePauli (Q2 i))).trace / 2) / 4 else
        ((onePauli (P1 i) * onePauli 0 * onePauli (P2 i))ᴴ *
        (onePauli (Q1 i) * onePauli 0 * onePauli (Q2 i))).trace / 2) =
      if (if i ∈ S then (P1 i = Q1 i ∧ P2 i = Q2 i) else Q1 i = Q2 i) then 1 else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      exact single_avg _ _ _ _
    · simp only [hi, if_false]
      obtain ⟨h1, h2⟩ := hP i hi
      rw [h1, h2, onePauli_zero]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one]
      rw [trace_onePauli_mul]
      by_cases h : Q1 i = Q2 i <;> simp [h]
  simp_rw [hfac]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.1]
      · simp [restrict, hi, (hP i hi).1]
    · funext i
      by_cases hi : i ∈ S
      · have := h i; simp [hi] at this; simp [restrict, hi, this.2]
      · simp [restrict, hi, (hP i hi).2]
    · funext i
      by_cases hi : i ∈ S
      · simp [restrict, hi]
      · have := h i; simp [hi] at this; simp [restrict, hi, this]
  · rintro ⟨h1, h2, h3⟩ i
    by_cases hi : i ∈ S
    · have e1 := congrFun h1 i
      have e2 := congrFun h2 i
      simp [restrict, hi] at e1 e2
      simp [hi, e1, e2]
    · have e3 := congrFun h3 i
      simp [restrict, hi] at e3
      simp [hi, e3]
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_support_iff (p : Pauli n) (i : Fin n) : i ∈ support p ↔ p i ≠ 0 := by
  simp [support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma letterMul_self (x : Fin 4) : letterMul x x = 0 := by
  fin_cases x <;> simp [letterMul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_conjTranspose (P : Pauli n) : (pauliMatrix P)ᴴ = pauliMatrix P := by
  rw [pauliMatrix_eq_tens, tens_conjTranspose]
  simp_rw [onePauli_conjTranspose]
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
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma mem_pairSupport_iff (P : Pauli n × Pauli n) (i : Fin n) :
    i ∈ pairSupport P ↔ P.1 i ≠ 0 ∨ P.2 i ≠ 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma not_mem_pairSupport_iff (P : Pauli n × Pauli n) (i : Fin n) :
    i ∉ pairSupport P ↔ P.1 i = 0 ∧ P.2 i = 0 := by
  simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_iff (Q P : Pauli n × Pauli n) : confuses Q P ↔
    (∀ i ∈ pairSupport P, Q.1 i = P.1 i ∧ Q.2 i = P.2 i) ∧
      (∀ i ∉ pairSupport P, Q.1 i = Q.2 i) := by
  unfold confuses restrict
  simp only [funext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
    · have := h1 i; simpa [hi] using this
    · have := h2 i; simpa [hi] using this
    · have := h3 i; simpa [hi] using this
  · rintro ⟨h1, h3⟩
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ pairSupport P
      · simp [hi, (h1 i hi).1]
      · simp [hi, ((not_mem_pairSupport_iff P i).1 hi).1]
    · by_cases hi : i ∈ pairSupport P
      · simp [hi, (h1 i hi).2]
      · simp [hi, ((not_mem_pairSupport_iff P i).1 hi).2]
    · by_cases hi : i ∈ pairSupport P
      · simp [hi]
      · simp [hi, h3 i hi]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
lemma confuses_support {Q P : Pauli n × Pauli n} (h : confuses Q P) :
    pairSupport P ⊆ pairSupport Q := by
  intro i hi
  rw [confuses_iff] at h
  obtain ⟨e1, e2⟩ := h.1 i hi
  rw [mem_pairSupport_iff] at hi ⊢
  rw [e1, e2]; exact hi
end LindbladStructLearn.AAux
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_leftRight {I : Type*} [Fintype I] [DecidableEq I] (a b X : Op I) :
    applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
  ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_sub {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g - h) X = applySuper g X - applySuper h X := by
  ext i j
  simp [applySuper, sub_mul, Finset.sum_sub_distrib]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma lindbladSuper_eq (x : Pauli n × Pauli n → ℂ) :
    lindbladSuper x = ∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0),
      x P • termSuper P := rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ext_single {k : ℕ} (b : Idx n k) (P : Pauli n × Pauli n) :
    ext (Pi.single b (1 : ℂ)) P = if P = b.1 then 1 else 0 := by
  unfold ext
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]
    intro e; apply h2; rw [← e]
  · exact absurd (h2 ▸ b.2) h1
  · rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma lindbladSuper_single {k : ℕ} (b : Idx n k) :
    lindbladSuper (ext (Pi.single b (1 : ℂ))) = termSuper b.1 := by
  rw [lindbladSuper_eq]
  rw [Finset.sum_eq_single b.1]
  · rw [ext_single, if_pos rfl, one_smul]
  · intro P _ hP
    rw [ext_single, if_neg hP, zero_smul]
  · intro h
    exfalso; apply h
    simp [b.2.1]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_termSuper (Q : Pauli n × Pauli n) (X : Op (Qubits n)) :
    applySuper (termSuper Q) X =
      chi Q.1 Q.2 X - ((1 / 2 : ℂ) * pauliPhase Q.2 Q.1) •
        (chi (pauliProd Q.2 Q.1) 0 X + chi 0 (pauliProd Q.2 Q.1) X) := by
  rw [termSuper, applySuper_sub, applySuper_smul, applySuper_add, applySuper_leftRight,
    applySuper_leftRight, applySuper_leftRight, pauliMatrix_mul]
  simp only [chi, pauliMatrix_zero, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_add (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R + g R) = pauliAvg S f + pauliAvg S g := by
  simp [pauliAvg, Finset.sum_add_distrib, add_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  simp [pauliAvg, Finset.sum_sub_distrib, sub_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliAvg_mul (S : Finset (Fin n)) (c : ℂ) (f : Pauli n → ℂ) :
    pauliAvg S (fun R => c * f R) = c * pauliAvg S f := by
  rw [pauliAvg, pauliAvg, ← Finset.mul_sum, mul_div_assoc]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ntr_sub (A B : Op (Qubits n)) : ntr (A - B) = ntr A - ntr B := by
  simp [ntr, Matrix.trace_sub, sub_div]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma locChi (P Q : Pauli n × Pauli n) :
    pauliAvg (pairSupport P) (fun R =>
      ntr ((chi P.1 P.2 (pauliMatrix R))ᴴ * chi Q.1 Q.2 (pauliMatrix R))) =
      if confuses Q P then 1 else 0 := by
  rw [lemma_2_8_aux P.1 P.2 Q.1 Q.2 (pairSupport P) (by simp)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma confuses_W0 (W : Pauli n) (a : Pauli n × Pauli n) :
    confuses (W, 0) a ↔ a.2 = 0 ∧ W = a.1 := by
  rw [confuses_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha2 : a.2 = 0 := by
      funext i
      by_cases hi : i ∈ pairSupport a
      · exact ((h1 i hi).2).symm
      · exact ((not_mem_pairSupport_iff a i).1 hi).2
    refine ⟨ha2, ?_⟩
    funext i
    by_cases hi : i ∈ pairSupport a
    · exact (h1 i hi).1
    · have e := h2 i hi
      simp only at e
      rw [e, ((not_mem_pairSupport_iff a i).1 hi).1]; rfl
  · rintro ⟨h1, h2⟩
    subst h2
    refine ⟨fun i _ => ⟨rfl, by simp [h1]⟩, fun i hi => ?_⟩
    exact ((not_mem_pairSupport_iff a i).1 hi).1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma not_confuses_0W (W : Pauli n) (a : Pauli n × Pauli n) (ha : a.1 ≠ 0) :
    ¬ confuses (0, W) a := by
  rw [confuses_iff]
  rintro ⟨h1, _⟩
  apply ha
  funext i
  by_cases hi : i ∈ pairSupport a
  · exact ((h1 i hi).1).symm
  · exact ((not_mem_pairSupport_iff a i).1 hi).1
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma Amat_apply {k : ℕ} (a b : Idx n k) :
    Amat n k a b = (if confuses b.1 a.1 then 1 else 0) -
      (1 / 2 : ℂ) * (if a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1 then
        pauliPhase b.1.2 b.1.1 else 0) := by
  unfold Amat locFourier
  rw [lindbladSuper_single]
  simp_rw [applySuper_termSuper, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, ntr_sub,
    ntr_smul, ntr_add, mul_add]
  rw [pauliAvg_sub, pauliAvg_add, pauliAvg_mul, pauliAvg_mul, locChi a.1 b.1,
    locChi a.1 (pauliProd b.1.2 b.1.1, 0), locChi a.1 (0, pauliProd b.1.2 b.1.1)]
  rw [if_neg (not_confuses_0W _ _ a.2.1)]
  by_cases h : a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1
  · have hc : confuses (pauliProd b.1.2 b.1.1, 0) a.1 := (confuses_W0 _ _).2 ⟨h.1, h.2⟩
    simp only [if_pos hc, if_pos h]
    ring
  · have hc : ¬ confuses (pauliProd b.1.2 b.1.1, 0) a.1 := fun h' => h ((confuses_W0 _ _).1 h')
    simp only [if_neg hc, if_neg h]
    ring
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pairSupport_P0 (P : Pauli n) : pairSupport (P, 0) = support P := by
  ext i; simp [pairSupport, support]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma site_eq {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) :
    ((∑ P ∈ Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0 ∧ i ∈ pairSupport P),
      ‖ext y P‖₊ : ℝ≥0) : ℝ) = ss y i := by
  rw [NNReal.coe_sum]
  simp only [coe_nnnorm]
  unfold ss
  let g : Pauli n × Pauli n → ℝ := fun P =>
    if h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k then
      (if i ∈ pairSupport P then ‖y ⟨P, h⟩‖ else 0) else 0
  have hg : ∀ b : Idx n k, (if i ∈ pairSupport b.1 then ‖y b‖ else 0) = g b.1 := by
    intro b; simp only [g, dif_pos b.2]
  simp_rw [hg]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun P : Pauli n × Pauli n =>
    P.1 ≠ 0 ∧ (pairSupport P).card ≤ k)) (by simp) g]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  by_cases h : P.1 ≠ 0 ∧ (pairSupport P).card ≤ k
  · simp only [g, dif_pos h, if_pos h, ext]
    by_cases hi : i ∈ pairSupport P
    · simp [hi, h.1]
    · simp [hi]
  · simp only [g, dif_neg h, if_neg h, ext]
    split_ifs <;> simp
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma b1Norm_ext_eq {k : ℕ} (y : Idx n k → ℂ) : b1Norm (ext y) = (supN y : ℝ) := by
  unfold b1Norm supN
  congr 2
  funext i
  apply NNReal.eq
  rw [site_eq]
  rfl
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ss_le_b1 {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) : ss y i ≤ b1Norm (ext y) := by
  rw [b1Norm_ext_eq]
  have : ssN y i ≤ supN y := Finset.le_sup (f := ssN y) (Finset.mem_univ i)
  exact this
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma mem_W0 {k : ℕ} (b : Idx n k) (i : Fin n) :
    i ∈ pairSupport (pauliProd b.1.2 b.1.1, (0 : Pauli n)) → i ∈ pairSupport b.1 := by
  rw [pairSupport_P0, mem_support_iff, mem_pairSupport_iff]
  intro h
  by_contra h'
  push Not at h'
  apply h
  simp [pauliProd, h'.1, h'.2, letterMul_self]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma norm_letterPhase (a b : Fin 4) : ‖letterPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [letterPhase]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
lemma norm_Amat_le {k : ℕ} (a b : Idx n k) :
    ‖Amat n k a b‖ ≤ (if confuses b.1 a.1 then (1 : ℝ) else 0) +
      (1 / 2) * (if a.1 = (pauliProd b.1.2 b.1.1, 0) then 1 else 0) := by
  rw [Amat_apply]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · rw [norm_mul]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases h : a.1.2 = 0 ∧ pauliProd b.1.2 b.1.1 = a.1.1
    · rw [if_pos h, if_pos (Prod.ext h.2.symm h.1)]
      rw [pauliPhase, norm_prod]; simp [norm_letterPhase]
    · rw [if_neg h]; simp only [norm_zero]; split_ifs <;> norm_num
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_eq_mulVec (g : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) (i j : Qubits n) :
    applySuper g X i j = Matrix.mulVec g (fun p => X p.1 p.2) (i, j) := by
  simp [applySuper, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (g * h) X = applySuper g (applySuper h X) := by
  ext i j
  rw [applySuper_eq_mulVec, applySuper_eq_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext p
  rw [applySuper_eq_mulVec]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.CPT
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
lemma applySuper_leftRight (a b y : Op (Qubits n)) : applySuper (leftRight a b) y = a * y * b := by
  funext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_)); ring
end LindbladStructLearn.CPT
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
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma pauliAvg_sub (S : Finset (Fin n)) (f g : Pauli n → ℂ) :
    pauliAvg S (fun R => f R - g R) = pauliAvg S f - pauliAvg S g := by
  unfold pauliAvg; rw [Finset.sum_sub_distrib, sub_div]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma applySuper_lr (a b X : Op (Qubits n)) : applySuper (leftRight a b) X = a * X * b := by
  ext i j
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_insert (Z : Finset V → ℂ) {a : V} {X : Finset V} (ha : a ∉ X) :
    Wt Z (insert a X) = Wt (fun Y => Z (insert a Y)) X - Wt Z X := by
  unfold Wt
  rw [Finset.sum_powerset_insert ha, sub_eq_neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ Y = insert a (X \ Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩; · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha (hY' h)⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [this, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ]
    ring
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hY' := Finset.mem_powerset.1 hY
    have : insert a X \ insert a Y = X \ Y := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · subst h; exact ha h1
        · exact h2 h
    rw [this]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma moebius (T : Finset V) : ∀ Z : Finset V → ℂ, ∑ X ∈ T.powerset, Wt Z X = Z T := by
  induction T using Finset.induction_on with
  | empty => intro Z; simp [Wt]
  | insert a T ha ih =>
    intro Z
    rw [Finset.sum_powerset_insert ha]
    have h2 : ∑ X ∈ T.powerset, Wt Z (insert a X) =
        ∑ X ∈ T.powerset, (Wt (fun Y => Z (insert a Y)) X - Wt Z X) := by
      refine Finset.sum_congr rfl fun X hX => ?_
      exact Wt_insert Z (fun h => ha (Finset.mem_powerset.1 hX h))
    rw [h2, Finset.sum_sub_distrib, ih Z, ih (fun Y => Z (insert a Y))]
    ring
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
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_empty (E : Finset α → ℂ) : urs E ∅ = 0 := by
  rw [urs, dif_neg (by simp)]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_unfold (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty) :
    urs E S = E S - ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [urs, dif_pos hS]
  congr 1
  exact Finset.sum_attach _ (fun V => urs E V * E (S \ V))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_rec (E : Finset α → ℂ) (h0 : E ∅ = 1) (S : Finset α) (hS : S.Nonempty) :
    E S = ∑ V ∈ S.powerset.filter (fun V => S.min' hS ∈ V), urs E V * E (S \ V) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun V => V = S)]
  have e1 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => V = S) = {S} := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; rw [h]; exact ⟨⟨subset_rfl, Finset.min'_mem S hS⟩, rfl⟩
  have e2 : (S.powerset.filter (fun V => S.min' hS ∈ V)).filter (fun V => ¬ V = S) =
      S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun V _ => ?_
    exact and_comm
  rw [e1, e2, Finset.sum_singleton, sdiff_self, Finset.bot_eq_empty, h0, mul_one,
    urs_unfold E S hS]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_of_vanish (E : Finset α → ℂ) (S : Finset α) (h : ∀ U ⊆ S, U.Nonempty → E U = 0) :
    urs E S = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · rw [urs_unfold E S hS, h S subset_rfl hS, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun V hV => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hV
      have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
      rw [ih V hss (fun U hU hne => h U (hU.trans hV.1) hne), zero_mul]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; exact urs_empty E
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_sub_self (E : Finset α → ℂ) (S : Finset α) (hS : S.Nonempty)
    (h : ∀ U ⊆ S, U.Nonempty → U ≠ S → E U = 0) : urs E S = E S := by
  rw [urs_unfold E S hS, sub_eq_self]
  refine Finset.sum_eq_zero fun V hV => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hV
  have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
  rw [urs_of_vanish E V (fun U hU hne => h U (hU.trans hV.1) hne
    (fun hUS => (hss.trans_le' (hUS ▸ hU)).ne rfl)), zero_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma urs_split_step (E : Finset α → ℂ) (h0 : E ∅ = 1) (S X U : Finset α) (hUS : U ⊆ S)
    (hmul : ∀ U' ⊆ S, E U' = E (U' ∩ X) * E (U' \ X))
    (hU1 : (U ∩ X).Nonempty) (hU2 : (U \ X).Nonempty) (hU : U.Nonempty) (hr : U.min' hU ∈ X)
    (IH : ∀ V ⊂ U, (V ∩ X).Nonempty → (V \ X).Nonempty → urs E V = 0) : urs E U = 0 := by
  set r := U.min' hU with hrdef
  have hrU : r ∈ U := U.min'_mem hU
  have hUX : ¬ U ⊆ X := by
    obtain ⟨x, hx⟩ := hU2
    rw [Finset.mem_sdiff] at hx
    exact fun h => hx.2 (h hx.1)
  have key := urs_rec E h0 U hU
  have hterm : ∀ V ∈ U.powerset.filter (fun V => r ∈ V), urs E V * E (U \ V) =
      (if V = U then urs E U else 0) +
        (if V ⊆ X then urs E V * E ((U ∩ X) \ V) * E (U \ X) else 0) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_powerset] at hV
    by_cases hVU : V = U
    · subst hVU
      rw [if_pos rfl, if_neg hUX, sdiff_self, Finset.bot_eq_empty, h0]; ring
    · rw [if_neg hVU, zero_add]
      by_cases hVX : V ⊆ X
      · rw [if_pos hVX, hmul (U \ V) (Finset.sdiff_subset.trans hUS)]
        have s1 : (U \ V) ∩ X = (U ∩ X) \ V := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have s2 : (U \ V) \ X = U \ X := by
          ext x; simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h => h3 (hVX h)⟩, h3⟩
        rw [s1, s2]; ring
      · rw [if_neg hVX]
        have hss : V ⊂ U := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hVU⟩
        have h1 : (V ∩ X).Nonempty := ⟨r, Finset.mem_inter.2 ⟨hV.2, hr⟩⟩
        have h2 : (V \ X).Nonempty := by
          rw [Finset.not_subset] at hVX
          obtain ⟨x, hx, hxX⟩ := hVX
          exact ⟨x, Finset.mem_sdiff.2 ⟨hx, hxX⟩⟩
        rw [IH V hss h1 h2, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' _ U (fun _ => urs E U), if_pos (by simp [hrU]), ← Finset.sum_filter] at key
  have hfil : (U.powerset.filter (fun V => r ∈ V)).filter (fun V => V ⊆ X) =
      (U ∩ X).powerset.filter (fun V => (U ∩ X).min' hU1 ∈ V) := by
    have hm : (U ∩ X).min' hU1 = r := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_inter.2 ⟨hrU, hr⟩)
      · exact Finset.min'_le _ _ (Finset.mem_inter.1 ((U ∩ X).min'_mem hU1)).1
    rw [hm, Finset.filter_filter]
    ext V
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hfil, ← Finset.sum_mul, ← urs_rec E h0 (U ∩ X) hU1, ← hmul U hUS] at key
  linear_combination -key
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
theorem urs_split (E : Finset α → ℂ) (h0 : E ∅ = 1) (S W : Finset α)
    (hmul : ∀ U ⊆ S, E U = E (U ∩ W) * E (U \ W))
    (h1 : (S ∩ W).Nonempty) (h2 : (S \ W).Nonempty) : urs E S = 0 := by
  suffices H : ∀ U, U ⊆ S → (U ∩ W).Nonempty → (U \ W).Nonempty → urs E U = 0 from
    H S subset_rfl h1 h2
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hUS hU1 hU2
    have hU : U.Nonempty := hU1.mono Finset.inter_subset_left
    by_cases hr : U.min' hU ∈ W
    · exact urs_split_step E h0 S W U hUS hmul hU1 hU2 hU hr
        (fun V hV a b => ih V hV (hV.subset.trans hUS) a b)
    · have hA : ∀ U' ⊆ S, U' ∩ (S \ W) = U' \ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, -, c⟩; exact ⟨a, c⟩
        · rintro ⟨a, c⟩; exact ⟨a, hU' a, c⟩
      have hB : ∀ U' ⊆ S, U' \ (S \ W) = U' ∩ W := by
        intro U' hU'; ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, c⟩; exact ⟨a, by by_contra hw; exact c ⟨hU' a, hw⟩⟩
        · rintro ⟨a, c⟩; exact ⟨a, fun h => h.2 c⟩
      refine urs_split_step E h0 S (S \ W) U hUS ?_ ?_ ?_ hU ?_ ?_
      · intro U' hU'; rw [hA U' hU', hB U' hU', mul_comm]; exact hmul U' hU'
      · rw [hA U hUS]; exact hU2
      · rw [hB U hUS]; exact hU1
      · exact Finset.mem_sdiff.2 ⟨hUS (U.min'_mem hU), hr⟩
      · intro V hV a b
        have hVS : V ⊆ S := hV.subset.trans hUS
        rw [hA V hVS] at a; rw [hB V hVS] at b
        exact ih V hV hVS b a
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
variable {s}
variable (s)
lemma anch_of_unsplit (X : Finset (Fin n)) (C : Finset ι)
    (hsplit : ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ b ∈ A, ∃ c ∈ C \ A, ¬ Disjoint (s b) (s c))
    (htouch : ∃ b ∈ C, ¬ Disjoint (s b) X) : Anch s X C := by
  set A := C.filter (Rch s X C) with hA
  by_contra hcon
  have hne : (C \ A).Nonempty := by
    unfold Anch at hcon
    push Not at hcon
    obtain ⟨b, hb, hnb⟩ := hcon
    exact ⟨b, Finset.mem_sdiff.2 ⟨hb, fun h => hnb (Finset.mem_filter.1 h).2⟩⟩
  obtain ⟨b0, hb0, hb0X⟩ := htouch
  have hAne : A.Nonempty := ⟨b0, Finset.mem_filter.2 ⟨hb0, Rch.base hb0 hb0X⟩⟩
  obtain ⟨b, hb, c, hc, hd⟩ := hsplit A (Finset.filter_subset _ _) hAne hne
  rw [Finset.mem_sdiff] at hc
  exact hc.2 (Finset.mem_filter.2 ⟨hc.1, Rch.step (Finset.mem_filter.1 hb).2 hc.1 hd⟩)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma applySuper_one (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  ext i j
  simp only [applySuper, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  · intro r _ hr; simp [Ne.symm hr]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ Q = if Q.1 = 0 ∧ Q.2 = 0 then 1 else 0 := by
  unfold Ef Lsum
  rw [Finset.sum_empty, smul_zero, NormedSpace.exp_zero]
  unfold locFourier
  have e : ∀ R : Pauli n, applySuper (1 : Super (Qubits n) (Qubits n)) (pauliMatrix R) =
      chi 0 0 (pauliMatrix R) := by
    intro R; rw [applySuper_one]; simp [chi, pauliMatrix_zero]
  simp_rw [e]
  rw [lemma_2_8_aux Q.1 Q.2 0 0 (pairSupport Q) (by simp)]
  have hr : ∀ S : Finset (Fin n), restrict S (0 : Pauli n) = 0 := by
    intro S; funext i; simp [restrict]
  simp only [hr, true_and, and_true]
  by_cases h1 : Q.1 = 0 <;> by_cases h2 : Q.2 = 0 <;> simp [h1, h2, eq_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_oneD (X : Op (Qubits n)) : applySuper (1 : Super (Qubits n) (Qubits n)) X = X := by
  funext i j
  simp only [applySuper, Matrix.one_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma applySuper_Lt (P : Pauli n × Pauli n) (X : Op (Qubits n)) :
    applySuper (Lt P) X = pauliMatrix P.1 * X * pauliMatrix P.2 -
      (1 / 2 : ℂ) • (pauliMatrix P.2 * pauliMatrix P.1 * X + X * (pauliMatrix P.2 * pauliMatrix P.1)) := by
  rw [Lt, applySuper_sub, applySuper_smul, applySuper_add, applySuper_lr, applySuper_lr, applySuper_lr,
    Matrix.mul_one, Matrix.one_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma chi_conjTranspose (P1 P2 R : Pauli n) :
    (chi P1 P2 (pauliMatrix R))ᴴ = pauliMatrix P2 * pauliMatrix R * pauliMatrix P1 := by
  simp only [chi, Matrix.conjTranspose_mul, pauliMatrix_conjTranspose, mul_assoc]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma ntr_sub' (a b : Op (Qubits n)) : ntr (a - b) = ntr a - ntr b := by
  simp [ntr, Matrix.trace_sub, sub_div]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Lt_mem_Ann (P : Pauli n × Pauli n) : Lt P ∈ Ann := by
  intro X
  rw [applySuper_Lt, ntr_sub', ntr_smul, ntr_add]
  have e1 : ntr (pauliMatrix P.1 * X * pauliMatrix P.2) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm, ← mul_assoc]
  have e2 : ntr (X * (pauliMatrix P.2 * pauliMatrix P.1)) = ntr (pauliMatrix P.2 * pauliMatrix P.1 * X) := by
    unfold ntr; rw [Matrix.trace_mul_comm]
  rw [e1, e2]; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma mul_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) (h : Super (Qubits n) (Qubits n)) :
    g * h ∈ Ann := fun X => by rw [applySuper_mul]; exact hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma exp_sub_one_mem_Ann {g : Super (Qubits n) (Qubits n)} (hg : g ∈ Ann) :
    NormedSpace.exp g - 1 ∈ Ann := by
  let _ : NormedRing (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Super (Qubits n) (Qubits n)) := Matrix.linftyOpNormedAlgebra
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g
  have hc : IsClosed ((Ann (n := n)) : Set (Super (Qubits n) (Qubits n))) :=
    Submodule.closed_of_finiteDimensional (Ann (n := n))
  have ht := ((Filter.tendsto_add_atTop_iff_nat 1).2 h1.tendsto_sum_nat).sub_const 1
  refine hc.mem_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [pow_succ']; exact mul_mem_Ann hg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
lemma Ef_triv (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (Y : Finset ι) :
    Ef T t y Y (0, 0) = 1 := by
  have hL : (t : ℂ) • Lsum T y Y ∈ Ann :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Lt_mem_Ann _))
  have hE := exp_sub_one_mem_Ann hL
  have hs : pairSupport ((0, 0) : Pauli n × Pauli n) = ∅ := by
    simp [pairSupport, support_zero']
  have hp : paulisOn (∅ : Finset (Fin n)) = {0} := by
    ext R; simp only [paulisOn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_empty, Finset.mem_singleton]
    constructor
    · intro h; funext i; by_contra hi
      have : i ∈ support R := (mem_support_iff _ _).2 hi
      rw [h] at this; simp at this
    · rintro rfl; exact support_zero'
  unfold Ef locFourier pauliAvg
  rw [hs, hp, Finset.sum_singleton, Finset.card_empty, pow_zero, div_one, chi_conjTranspose,
    pauliMatrix_zero, one_mul, mul_one, one_mul]
  have := hE 1
  rw [applySuper_sub, ntr_sub', applySuper_oneD, ntr_one', sub_eq_zero] at this
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma restrict_restrict (U V : Finset (Fin n)) (P : Pauli n) :
    restrict V (restrict U P) = restrict (U ∩ V) P := by
  funext i; simp only [restrict, Finset.mem_inter]; by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_rpair (U V : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    rpair V (rpair U Q) = rpair (U ∩ V) Q := by
  simp only [rpair, restrict_restrict]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_eq_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} (h : Disjoint U (pairSupport Q)) :
    rpair U Q = (0, 0) := by
  simp only [rpair, Prod.mk.injEq]
  constructor <;> funext i <;> simp only [restrict, Pi.zero_apply] <;> split_ifs with hi
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_left _ (by simp [support, hne]))
  · rfl
  · by_contra hne
    exact Finset.disjoint_left.1 h hi (Finset.mem_union_right _ (by simp [support, hne]))
  · rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_ne_zero {U : Finset (Fin n)} {Q : Pauli n × Pauli n} {s : Fin n} (hs : s ∈ pairSupport Q)
    (hU : s ∈ U) : ¬ ((rpair U Q).1 = 0 ∧ (rpair U Q).2 = 0) := by
  rintro ⟨h1, h2⟩
  rcases Finset.mem_union.1 hs with h | h
  · have := congrFun h1 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
  · have := congrFun h2 s; simp only [rpair, restrict, if_pos hU, Pi.zero_apply] at this
    simp [support, this] at h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma sub_tsupp {A : Finset ι} {a : ι} (ha : a ∈ A) : pairSupport (T a) ⊆ tsupp T A := by
  intro i hi; exact Finset.mem_biUnion.2 ⟨a, ha, hi⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_empty_rpair (t : ℝ) (y : ι → ℂ) (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y ∅ (rpair U Q) = if Disjoint U (pairSupport Q) then 1 else 0 := by
  rw [Ef_empty]
  by_cases h : Disjoint U (pairSupport Q)
  · rw [if_pos h, rpair_eq_zero h, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h, if_neg]
    obtain ⟨s, hsU, hsQ⟩ := Finset.not_disjoint_iff.1 h
    exact rpair_ne_zero hsQ hsU
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_empty (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) : Kf T t y ∅ Q = 0 := by
  unfold Kf
  apply urs_of_vanish
  intro U hU hne
  rw [Ef_empty_rpair, if_neg]
  obtain ⟨s, hs⟩ := hne
  exact Finset.not_disjoint_iff.2 ⟨s, hs, hU hs⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_split_rpair (t : ℝ) (y : ι → ℂ) (A B : Finset ι) (hd : Disjoint A B) (V : Finset (Fin n))
    (hA : ∀ a ∈ A, pairSupport (T a) ⊆ V) (hB : ∀ b ∈ B, Disjoint (pairSupport (T b)) V)
    (U : Finset (Fin n)) (Q : Pauli n × Pauli n) :
    Ef T t y (A ∪ B) (rpair U Q) =
      Ef T t y A (rpair (U ∩ V) Q) * Ef T t y B (rpair (U \ V) Q) := by
  rw [Ef_split T t y A B hd V hA hB, rpair_rpair, rpair_rpair,
    show U ∩ (Finset.univ \ V) = U \ V by ext i; simp [Finset.mem_sdiff, Finset.mem_inter]]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_untouched (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (s : Fin n)
    (hs : s ∈ pairSupport Q) (hsY : s ∉ tsupp T Y) : Kf T t y Y Q = 0 := by
  unfold Kf
  set V : Finset (Fin n) := Finset.univ \ {s} with hV
  have hA : ∀ a ∈ Y, pairSupport (T a) ⊆ V := by
    intro a ha i hi
    simp only [hV, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    rintro rfl; exact hsY (sub_tsupp T ha hi)
  have hE : ∀ U : Finset (Fin n), Ef T t y Y (rpair U Q) =
      Ef T t y Y (rpair (U \ {s}) Q) * (if s ∈ U then 0 else 1) := by
    intro U
    have h := Ef_split_rpair T t y Y ∅ (Finset.disjoint_empty_right _) V hA (by simp) U Q
    rw [Finset.union_empty] at h
    rw [h]
    have e1 : U ∩ V = U \ {s} := by ext i; simp [hV, Finset.mem_sdiff]
    have e2 : U \ V = U ∩ {s} := by ext i; simp [hV, Finset.mem_sdiff, Finset.mem_inter]
    rw [e1, e2, Ef_empty_rpair]
    congr 1
    by_cases hsU : s ∈ U
    · rw [if_pos hsU, if_neg]
      rw [Finset.not_disjoint_iff]; exact ⟨s, by simp [hsU], hs⟩
    · rw [if_neg hsU, if_pos]
      rw [Finset.disjoint_left]; intro i hi; simp only [Finset.mem_inter, Finset.mem_singleton] at hi
      exact absurd (hi.2 ▸ hi.1) hsU
  by_cases hS : (pairSupport Q \ {s}).Nonempty
  · apply urs_split _ (by rw [rpair_eq_zero (Finset.disjoint_empty_left _)]; exact Ef_triv T t y Y)
      (pairSupport Q) {s}
    · intro U _
      have h1 := hE U
      have h2 := hE (U ∩ {s})
      have e3 : (U ∩ {s}) \ {s} = (∅ : Finset (Fin n)) := by ext i; simp
      rw [e3, rpair_eq_zero (Finset.disjoint_empty_left _), Ef_triv, one_mul] at h2
      rw [h1, h2]
      by_cases hsU : s ∈ U
      · simp [hsU]
      · simp [hsU, mul_comm]
    · exact ⟨s, by simp [hs]⟩
    · exact hS
  · have hSs : pairSupport Q = {s} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨hs, fun x hx => ?_⟩
      by_contra hxs; exact hS ⟨x, by simp [hx, hxs]⟩
    rw [hSs, urs_sub_self _ _ ⟨s, Finset.mem_singleton_self s⟩]
    · rw [hE, if_pos (Finset.mem_singleton_self s), mul_zero]
    · intro U hU hne hUs
      rcases Finset.subset_singleton_iff.1 hU with h | h
      · exact absurd h hne.ne_empty
      · exact absurd h hUs
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Wt_Kf_cover (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C : Finset ι) (s : Fin n)
    (hs : s ∈ pairSupport Q) (hsC : s ∉ tsupp T C) : Wt (fun Y => Kf T t y Y Q) C = 0 := by
  unfold Wt
  apply Finset.sum_eq_zero
  intro Y hY
  show (-1 : ℂ) ^ (C \ Y).card * Kf T t y Y Q = 0
  rw [Kf_untouched T t y Y Q s hs (fun h => hsC ?_), mul_zero]
  obtain ⟨b, hb, hsb⟩ := Finset.mem_biUnion.1 h
  exact Finset.mem_biUnion.2 ⟨b, Finset.mem_powerset.1 hY hb, hsb⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uc_ge_one : ∀ m : ℕ, 1 ≤ uc m
  | 0 => by simp [uc]
  | m + 1 => by have := uc_ge_one m; simp only [uc]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uD_nonneg : ∀ m : ℕ, 0 ≤ uD m
  | 0 => by simp [uD]
  | m + 1 => by have := uD_nonneg m; simp only [uD]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_nonneg' (y : Idx n k → ℂ) : 0 ≤ b1Norm (ext y) := by
  rw [b1Norm_ext_eq]; exact NNReal.coe_nonneg _
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma b1_le_const (y : Idx n k → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ss y i ≤ C) :
    b1Norm (ext y) ≤ C := by
  rw [b1Norm_ext_eq y]
  have : supN y ≤ ⟨C, hC⟩ := by
    apply Finset.sup_le
    intro i _
    show ss y i ≤ C
    exact h i
  exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma ss_eq_sum (y : Idx n k → ℂ) (i : Fin n) :
    ss y i = ∑ b : Idx n k, if i ∈ pairSupport b.1 then ‖y b‖ else 0 := rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_ne_imp (a b : Idx n k) (h : Amat n k a b ≠ 0) :
    confuses b.1 a.1 ∨ a.1 = (pauliProd b.1.2 b.1.1, 0) := by
  by_contra hc
  push Not at hc
  apply h
  have := norm_Amat_le a b
  rw [if_neg hc.1, if_neg hc.2] at this
  simpa using this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_supp (a b : Idx n k) (h : Amat n k a b ≠ 0) (i : Fin n) (hi : i ∈ pairSupport a.1) :
    i ∈ pairSupport b.1 := by
  rcases Amat_ne_imp a b h with h | h
  · exact confuses_support h hi
  · exact mem_W0 b i (h ▸ hi)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma CG_nonneg (m : ℕ) : 0 ≤ CG m := by
  have := uB_nonneg m; unfold CG; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Kf_congr_y (t : ℝ) (y y' : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n)
    (h : ∀ b ∈ Y, y b = y' b) : Kf T t y Y Q = Kf T t y' Y Q := by
  have : Lsum T y Y = Lsum T y' Y := Finset.sum_congr rfl (fun b hb => by rw [h b hb])
  simp only [Kf, Ef, this]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma sum_powerset_split (s : Finset ι) (f : Finset ι → ℂ) :
    ∑ C ∈ s.powerset, f C = f ∅ + ∑ b ∈ s, f {b} +
      ∑ C ∈ s.powerset.filter (fun C => 2 ≤ C.card), f C := by
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun C => 2 ≤ C.card)]
  have e : s.powerset.filter (fun C => ¬ 2 ≤ C.card) = insert ∅ (s.image (fun b => {b})) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image, not_le]
    constructor
    · rintro ⟨hC, hc⟩
      interval_cases h : C.card
      · exact Or.inl (Finset.card_eq_zero.1 h)
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h
        exact Or.inr ⟨b, hC (Finset.mem_singleton_self b), rfl⟩
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · simp
      · simp [hb]
  rw [e, Finset.sum_insert, Finset.sum_image]
  · ring
  · intro a _ b _ h; simpa using h
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma pairSupport_nonempty_of (a : Idx n k) : (pairSupport a.1).Nonempty := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a.2.1
  exact ⟨j, Finset.mem_union_left _ (by simpa [support] using hj)⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_le_ss (y : Idx n k → ℂ) (b : Idx n k) (i : Fin n) (hi : i ∈ pairSupport b.1) :
    ‖y b‖ ≤ ss y i := by
  classical
  unfold ss
  have := Finset.single_le_sum (f := fun c : Idx n k => if i ∈ pairSupport c.1 then ‖y c‖ else 0)
    (fun c _ => by split_ifs <;> simp) (Finset.mem_univ b)
  simpa [hi] using this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma norm_le_b1e (y : Idx n k → ℂ) (b : Idx n k) : ‖y b‖ ≤ b1Norm (ext y) := by
  obtain ⟨i, hi⟩ := pairSupport_nonempty_of b
  exact (norm_le_ss y b i hi).trans (ss_le_b1 y i)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma not_mem_pairSupport {P : Pauli n × Pauli n} {j : Fin n} (h : j ∉ pairSupport P) :
    P.1 j = 0 ∧ P.2 j = 0 := by
  simp only [pairSupport, support, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, not_or, not_not] at h
  exact h
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
lemma card_sub_le (V : Finset (Fin n)) :
    ((Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ V)).card : ℝ) ≤ 16 ^ V.card := by
  let f : Idx n k → (V → Fin 4 × Fin 4) := fun a j => (a.1.1 j, a.1.2 j)
  have hinj : Set.InjOn f (Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ V) : Set (Idx n k)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hj : j ∈ V
      · exact congrArg Prod.fst (congrFun hab ⟨j, hj⟩)
      · rw [(not_mem_pairSupport (fun h => hj (ha h))).1, (not_mem_pairSupport (fun h => hj (hb h))).1]
    · funext j
      by_cases hj : j ∈ V
      · exact congrArg Prod.snd (congrFun hab ⟨j, hj⟩)
      · rw [(not_mem_pairSupport (fun h => hj (ha h))).2, (not_mem_pairSupport (fun h => hj (hb h))).2]
  have h1 := Finset.card_le_card_of_injOn f (t := Finset.univ) (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe] at h1
  have : ((4 * 4) ^ V.card : ℕ) = (16 : ℝ) ^ V.card := by norm_num
  rw [← this]; exact_mod_cast h1
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma tsupp_card_le (C : Finset (Idx n k)) :
    (tsupp (fun b : Idx n k => b.1) C).card ≤ k * C.card := by
  unfold tsupp
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun b _ => b.2.2).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Amat_eq (a b : Idx n k) : Amat n k a b = locFourier (Lt b.1) a.1 := by
  classical
  unfold Amat
  congr 1
  unfold lindbladSuper Lt
  rw [Finset.sum_eq_single b.1]
  · have : ext (Pi.single b (1 : ℂ)) b.1 = 1 := by
      simp [ext, b.2]
    rw [this, one_smul]
  · intro P _ hP
    have : ext (Pi.single b (1 : ℂ)) P = 0 := by
      unfold ext
      split_ifs with h
      · rw [Pi.single_apply, if_neg]
        intro he; exact hP (by rw [← he])
      · rfl
    rw [this, zero_smul]
  · intro hb
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b.1, b.2.1⟩) hb
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wt_empty' {V : Type*} [DecidableEq V] (Z : Finset V → ℂ) : Wt Z ∅ = Z ∅ := by
  simp [Wt]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wt_single' {V : Type*} [DecidableEq V] (Z : Finset V → ℂ) (b : V) : Wt Z {b} = Z {b} - Z ∅ := by
  unfold Wt
  have e : ({b} : Finset V).powerset = {∅, {b}} := by
    ext Y; simp [Finset.subset_singleton_iff]
  rw [e, Finset.sum_pair (Finset.singleton_nonempty b).ne_empty.symm]
  simp; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_empty (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) : Wa t y a ∅ = 0 := by
  unfold Wa; rw [Wt_empty']; exact Kf_empty _ t y a.1
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_single (t : ℝ) (y : Idx n k → ℂ) (a b : Idx n k) :
    Wa t y a {b} = Kf (fun b : Idx n k => b.1) t y {b} a.1 := by
  unfold Wa; rw [Wt_single', Kf_empty, sub_zero]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Kf_univ_eq (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) :
    Kf (fun b : Idx n k => b.1) t y Finset.univ a.1 =
      ∑ b, Wa t y a {b} + ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        Wa t y a C := by
  rw [← moebius Finset.univ (fun Y => Kf (fun b : Idx n k => b.1) t y Y a.1)]
  rw [sum_powerset_split]
  change Wa t y a ∅ + ∑ b, Wa t y a {b} + _ = _
  rw [Wa_empty, zero_add]; rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma decomp (t : ℝ) (l x : Idx n k → ℂ) (a : Idx n k) :
    (FK n k t l x - (Amat n k).mulVec (x - l)) a =
      ∑ b, ((Wa t x a {b} - Wa t l a {b}) / t - Amat n k a b * (x b - l b)) +
      ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        (Wa t x a C - Wa t l a C) / t := by
  simp only [Pi.sub_apply, FK, Matrix.mulVec, dotProduct]
  rw [Kf_univ_eq, Kf_univ_eq, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma tsupp_single (b : Idx n k) : tsupp (fun b : Idx n k => b.1) {b} = pairSupport b.1 := by
  simp [tsupp]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma term1 (t g : ℝ) (ht : 0 < t) (htg : t * g ≤ 1 / 32) (l x : Idx n k → ℂ) (a b : Idx n k)
    (hxb : ‖x b‖ ≤ 2 * g) (hlb : ‖l b‖ ≤ g) :
    ‖(Wa t x a {b} - Wa t l a {b}) / t - Amat n k a b * (x b - l b)‖ ≤
      if pairSupport a.1 ⊆ pairSupport b.1 then CG k * t * (3 * g) * ‖x b - l b‖ else 0 := by
  rw [Wa_single, Wa_single]
  split_ifs with hab
  · have hg : 0 ≤ g := le_trans (norm_nonneg _) hlb
    have hu : t * ‖x b‖ ≤ 1 / 16 := by nlinarith
    have hv : t * ‖l b‖ ≤ 1 / 16 := by nlinarith
    have h := Kf_single (fun b : Idx n k => b.1) k t ht b a.1 a.2.2 (pairSupport_nonempty_of a) x
      (x b) (l b) hu hv
    rw [Function.update_eq_self] at h
    rw [Kf_congr_y _ t (Function.update x b (l b)) l {b} a.1 (fun c hc => by
      rw [Finset.mem_singleton.1 hc, Function.update_self])] at h
    rw [← Amat_eq] at h
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e : (Kf (fun b : Idx n k => b.1) t x {b} a.1 - Kf (fun b : Idx n k => b.1) t l {b} a.1) / t
        - Amat n k a b * (x b - l b) =
        (Kf (fun b : Idx n k => b.1) t x {b} a.1 - Kf (fun b : Idx n k => b.1) t l {b} a.1 -
          t * Amat n k a b * (x b - l b)) / t := by
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    refine h.trans ?_
    have hCG := CG_nonneg k
    have h3 : ‖x b‖ + ‖l b‖ ≤ 3 * g := by linarith
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCG (sq_nonneg t))
    have hd := norm_nonneg (x b - l b)
    nlinarith
  · obtain ⟨s, hs, hsb⟩ := Finset.not_subset.1 hab
    have hsY : s ∉ tsupp (fun b : Idx n k => b.1) {b} := by rw [tsupp_single]; exact hsb
    rw [Kf_untouched _ t x {b} a.1 s hs hsY, Kf_untouched _ t l {b} a.1 s hs hsY]
    have hA : Amat n k a b = 0 := by
      by_contra hA; exact hsb (Amat_supp a b hA s hs)
    simp [hA]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma Wa_zero (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) (C : Finset (Idx n k))
    (h : ¬ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)) : Wa t y a C = 0 := by
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨s, hs, hsC⟩ := Finset.not_subset.1 h
    exact Wt_Kf_cover _ t y a.1 C s hs hsC
  · unfold Unsplit at h
    push Not at h
    obtain ⟨A, hAC, h1, h2, hs⟩ := h
    exact Wt_Kf_split _ t y a.1 C A hAC h1 h2 (fun b hb c hc => hs b hb c hc)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma term2 (t : ℝ) (ht : 0 < t) (l x : Idx n k → ℂ) (hx : ∀ b, t * ‖x b‖ ≤ 1 / 16)
    (hl : ∀ b, t * ‖l b‖ ≤ 1 / 16) (a : Idx n k) (C : Finset (Idx n k)) :
    ‖(Wa t x a C - Wa t l a C) / t‖ ≤
      if pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C then
        4 * uD k * uc k ^ C.card * MC t l x C else 0 := by
  split_ifs with hg
  · have h := Wt_Kf_diff (fun b : Idx n k => b.1) k t ht x l hx hl a.1 a.2.2 C
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    refine h.trans (le_of_eq ?_)
    unfold MC; ring
  · rw [Wa_zero t x a C hg, Wa_zero t l a C hg]; simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma R_bounds (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu0 : 0 ≤ u) (hu : 2 * t * u ≤ 1) :
    0 ≤ Real.exp (2 * t * u) - 1 ∧ Real.exp (2 * t * u) - 1 ≤ 4 * t * u := by
  have h0 : 0 ≤ 2 * t * u := by positivity
  constructor
  · have := Real.add_one_le_exp (2 * t * u); linarith
  · have h := Real.abs_exp_sub_one_le (x := 2 * t * u) (by rw [abs_of_nonneg h0]; exact hu)
    rw [abs_of_nonneg h0] at h
    have := le_abs_self (Real.exp (2 * t * u) - 1)
    linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma MC_nonneg (t : ℝ) (ht : 0 ≤ t) (l x : Idx n k → ℂ) (C : Finset (Idx n k)) : 0 ≤ MC t l x C := by
  unfold MC
  refine Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun c _ => ?_)
  have := Real.add_one_le_exp (2 * t * (‖x c‖ + ‖l c‖))
  have : 0 ≤ 2 * t * (‖x c‖ + ‖l c‖) := by positivity
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_a (t g : ℝ) (ht : 0 < t) (htg : t * g ≤ 1 / 32) (l x : Idx n k → ℂ)
    (hl : b1Norm (ext l) ≤ g) (hx : b1Norm (ext x) ≤ 2 * g) (i : Fin n) (a : Idx n k) :
    (if i ∈ pairSupport a.1 then ‖(FK n k t l x - (Amat n k).mulVec (x - l)) a‖ else 0) ≤
      ∑ b, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
          CG k * t * (3 * g) * ‖x b - l b‖ else 0) +
      ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
        (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C) then
          4 * uD k * uc k ^ C.card * MC t l x C else 0) := by
  have hg : 0 ≤ g := le_trans (b1_nonneg' l) hl
  have hxb : ∀ b, ‖x b‖ ≤ 2 * g := fun b => (norm_le_b1e x b).trans hx
  have hlb : ∀ b, ‖l b‖ ≤ g := fun b => (norm_le_b1e l b).trans hl
  have hx16 : ∀ b, t * ‖x b‖ ≤ 1 / 16 := fun b => by nlinarith [hxb b]
  have hl16 : ∀ b, t * ‖l b‖ ≤ 1 / 16 := fun b => by nlinarith [hlb b]
  by_cases hi : i ∈ pairSupport a.1
  · simp only [hi, if_true, true_and]
    rw [decomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      exact term1 t g ht htg l x a b (hxb b) (hlb b)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => ?_)
      exact term2 t ht l x hx16 hl16 a C
  · simp only [hi, if_false, false_and, Finset.sum_const_zero, add_zero, le_refl]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_b (t g : ℝ) (ht : 0 < t) (hg : 0 ≤ g) (l x : Idx n k → ℂ) (i : Fin n) (b : Idx n k) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
          CG k * t * (3 * g) * ‖x b - l b‖ else 0) ≤
      if i ∈ pairSupport b.1 then 16 ^ k * (CG k * t * (3 * g) * ‖x b - l b‖) else 0 := by
  have hc : 0 ≤ CG k * t * (3 * g) * ‖x b - l b‖ := by
    have := CG_nonneg k; positivity
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hib
  · refine mul_le_mul_of_nonneg_right ?_ hc
    have h1 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        pairSupport a.1 ⊆ pairSupport b.1)).card : ℝ) ≤
        (Finset.univ.filter (fun a : Idx n k => pairSupport a.1 ⊆ pairSupport b.1)).card := by
      exact_mod_cast Finset.card_le_card (fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
    refine h1.trans ((card_sub_le _).trans ?_)
    exact pow_le_pow_right₀ (by norm_num) b.2.2
  · have : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        pairSupport a.1 ⊆ pairSupport b.1) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hib (h.2 h.1)
    rw [this]; simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_C (t : ℝ) (ht : 0 < t) (l x : Idx n k → ℂ) (i : Fin n) (C : Finset (Idx n k)) :
    ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧
        Unsplit C) then 4 * uD k * uc k ^ C.card * MC t l x C else 0) ≤
      if Anch (fun b : Idx n k => pairSupport b.1) {i} C then
        (16 ^ k) ^ C.card * (4 * uD k * uc k ^ C.card * MC t l x C) else 0 := by
  have hβ : 0 ≤ 4 * uD k * uc k ^ C.card * MC t l x C := by
    have := uD_nonneg k; have := uc_ge_one k; have := MC_nonneg t ht.le l x C; positivity
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hex : ∃ a : Idx n k, i ∈ pairSupport a.1 ∧
      (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)
  · obtain ⟨a0, hia, hsub, hun⟩ := hex
    have hAnch : Anch (fun b : Idx n k => pairSupport b.1) {i} C := by
      apply anch_of_unsplit (fun b : Idx n k => pairSupport b.1) {i} C hun
      obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.1 (hsub hia)
      exact ⟨b, hb, Finset.not_disjoint_iff.2 ⟨i, hib, Finset.mem_singleton_self i⟩⟩
    rw [if_pos hAnch]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have h1 : ((Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C))).card : ℝ) ≤
        (Finset.univ.filter (fun a : Idx n k =>
          pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C)).card := by
      exact_mod_cast Finset.card_le_card (fun a ha => by simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2.1⟩)
    refine h1.trans ((card_sub_le _).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (tsupp_card_le C)
  · have : Finset.univ.filter (fun a : Idx n k => i ∈ pairSupport a.1 ∧
        (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧ Unsplit C)) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hex ⟨a, h⟩
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · positivity
    · exact le_rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma C_identity (t : ℝ) (l x : Idx n k → ℂ) (C : Finset (Idx n k)) :
    (16 ^ k) ^ C.card * (4 * uD k * uc k ^ C.card * MC t l x C) =
      4 * uD k * ∑ b ∈ C, (uc k * 16 ^ k * ‖x b - l b‖) *
        ∏ c ∈ C.erase b, (uc k * 16 ^ k * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) := by
  unfold MC
  have hb : ∀ b ∈ C, (uc k * 16 ^ k * ‖x b - l b‖) *
      ∏ c ∈ C.erase b, (uc k * 16 ^ k * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) =
      (uc k * 16 ^ k) ^ C.card * (‖x b - l b‖ *
        ∏ c ∈ C.erase b, (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)) := by
    intro b hbC
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_erase_add_one hbC, pow_succ]
    ring
  rw [Finset.sum_congr rfl hb, ← Finset.mul_sum, mul_pow]
  ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_pos (k : ℕ) : 0 < KK k := by
  have := uD_nonneg k; have := uc_ge_one k; have := CG_nonneg k
  unfold KK; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_ge (k : ℕ) : 32 ≤ KK k ∧ 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ KK k ∧
    3 * 16 ^ k * CG k + 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤ KK k := by
  have h1 : 0 ≤ 48 * Real.exp 1 * k * (uc k * 16 ^ k) := by have := uc_ge_one k; positivity
  have h2 : 0 ≤ 3 * 16 ^ k * CG k := by have := CG_nonneg k; positivity
  have h3 : 0 ≤ 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have := uD_nonneg k; positivity
  unfold KK
  refine ⟨by linarith, by linarith, by linarith⟩
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma per_i (k : ℕ) (hk : 1 ≤ k) (t g : ℝ) (ht : 0 < t) (hg : 0 < g) (htg : t * g ≤ 1 / KK k)
    (l x : Idx n k → ℂ) (hl : b1Norm (ext l) ≤ g) (hx : b1Norm (ext x) ≤ 2 * g) (i : Fin n) :
    ss (FK n k t l x - (Amat n k).mulVec (x - l)) i ≤
      KK k * (t * g) * b1Norm (ext (x - l)) := by
  set q : ℝ := uc k * 16 ^ k with hq
  set B : ℝ := b1Norm (ext (x - l)) with hB
  have hq1 : 1 ≤ q := by
    have := uc_ge_one k; have : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hB0 : 0 ≤ B := b1_nonneg' _
  have hKK := KK_pos k
  have he1 := Real.exp_pos 1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htg0 : 0 ≤ t * g := by positivity
  have hKtg : KK k * (t * g) ≤ 1 := by rw [le_div_iff₀ hKK] at htg; linarith
  have hKge : ∀ c : ℝ, 0 ≤ c → c ≤ KK k → c * (t * g) ≤ 1 := fun c hc hcK =>
    (mul_le_mul_of_nonneg_right hcK htg0).trans hKtg
  have huD := uD_nonneg k; have hCG := CG_nonneg k
  have h32 : t * g ≤ 1 / 32 := by
    have := hKge 32 (by norm_num) (KK_ge k).1; linarith
  have hxb : ∀ b, ‖x b‖ ≤ 2 * g := fun b => (norm_le_b1e x b).trans hx
  have hlb : ∀ b, ‖l b‖ ≤ g := fun b => (norm_le_b1e l b).trans hl
  
  rw [ss_eq_sum]
  refine (Finset.sum_le_sum fun a _ => per_a t g ht h32 l x hl hx i a).trans ?_
  rw [Finset.sum_add_distrib]
  have T1 : ∑ b : Idx n k, ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ pairSupport a.1 ⊆ pairSupport b.1 then
      CG k * t * (3 * g) * ‖x b - l b‖ else 0) ≤ (3 * 16 ^ k * CG k) * (t * g) * B := by
    refine (Finset.sum_le_sum fun b _ => per_b t g ht hg.le l x i b).trans ?_
    have e : ∑ b : Idx n k, (if i ∈ pairSupport b.1 then 16 ^ k * (CG k * t * (3 * g) * ‖x b - l b‖) else 0)
        = (3 * 16 ^ k * CG k) * (t * g) * ss (x - l) i := by
      rw [ss_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [Pi.sub_apply]; ring
      · simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (ss_le_b1 _ i) (by positivity)
  have T2 : ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
      ∑ a : Idx n k, (if i ∈ pairSupport a.1 ∧ (pairSupport a.1 ⊆ tsupp (fun b : Idx n k => b.1) C ∧
        Unsplit C) then 4 * uD k * uc k ^ C.card * MC t l x C else 0) ≤
      (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B := by
    refine (Finset.sum_le_sum fun C _ => per_C t ht l x i C).trans ?_
    have ef : ∀ f : Finset (Idx n k) → ℝ,
        ∑ C ∈ (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card),
          (if Anch (fun b : Idx n k => pairSupport b.1) {i} C then f C else 0) =
        ∑ C ∈ (Finset.univ : Finset (Finset (Idx n k))).filter
          (fun C => Anch (fun b : Idx n k => pairSupport b.1) {i} C ∧ 2 ≤ C.card), f C := by
      intro f
      rw [Finset.powerset_univ, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases h1 : Anch (fun b : Idx n k => pairSupport b.1) {i} C <;>
        by_cases h2 : 2 ≤ C.card <;> simp [h1, h2]
    rw [ef, Finset.sum_congr rfl fun C _ => C_identity t l x C, ← Finset.mul_sum]
    
    set w : Idx n k → ℝ := fun c => q * (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1) with hw
    set v : Idx n k → ℝ := fun b => q * ‖x b - l b‖ with hv
    have hRb : ∀ c, 0 ≤ Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1 ∧
        Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1 ≤ 4 * t * (‖x c‖ + ‖l c‖) := fun c =>
      R_bounds t ht.le _ (by positivity) (by nlinarith [hxb c, hlb c])
    have hw0 : ∀ b, 0 ≤ w b := fun b => mul_nonneg (by linarith) (hRb b).1
    have hv0 : ∀ b, 0 ≤ v b := fun b => mul_nonneg (by linarith) (norm_nonneg _)
    have hG : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1), w b ≤
        12 * q * (t * g) := by
      intro j
      rw [Finset.sum_filter]
      have h1 : ∑ b : Idx n k, (if j ∈ pairSupport b.1 then w b else 0) ≤
          ∑ b : Idx n k, (q * (4 * t)) * ((if j ∈ pairSupport b.1 then ‖x b‖ else 0) +
            (if j ∈ pairSupport b.1 then ‖l b‖ else 0)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · simp only [hw]; nlinarith [(hRb b).2]
        · simp
      refine h1.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← ss_eq_sum, ← ss_eq_sum]
      have := (ss_le_b1 x j).trans hx
      have := (ss_le_b1 l j).trans hl
      have : 0 ≤ q * (4 * t) := by positivity
      nlinarith
    have hD : ∀ j : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Idx n k => j ∈ pairSupport b.1), v b ≤
        q * B := by
      intro j
      rw [Finset.sum_filter]
      have e : ∑ b : Idx n k, (if j ∈ pairSupport b.1 then v b else 0) = q * ss (x - l) j := by
        rw [ss_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [hv]
      rw [e]; exact mul_le_mul_of_nonneg_left (ss_le_b1 _ j) (by linarith)
    have hsmall : 4 * Real.exp 1 * k * (12 * q * (t * g)) ≤ 1 := by
      have := hKge (48 * Real.exp 1 * k * q) (by positivity) (by rw [hq]; exact (KK_ge k).2.1)
      nlinarith
    have hm := anch_marked_le (fun b : Idx n k => pairSupport b.1) w v hw0 hv0 k hk (fun b => b.2.2)
      (12 * q * (t * g)) (q * B) (by positivity) (by positivity) hG hD hsmall i
    calc 4 * uD k * ∑ C ∈ Finset.univ.filter
          (fun C => Anch (fun b : Idx n k => pairSupport b.1) {i} C ∧ 2 ≤ C.card),
          ∑ b ∈ C, v b * ∏ c ∈ C.erase b, w c
        ≤ 4 * uD k * (8 * Real.exp 3 * k ^ 2 * (12 * q * (t * g)) * (q * B)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B := by ring
  have hsum : (3 * 16 ^ k * CG k) * (t * g) * B + (384 * Real.exp 3 * k ^ 2 * uD k * q ^ 2) * (t * g) * B
      ≤ KK k * (t * g) * B := by
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ htg0) hB0
    rw [hq]; exact (KK_ge k).2.2
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Idx n k))) (t := (Finset.univ : Finset (Idx n k))),
    Finset.sum_comm (s := (Finset.univ : Finset (Idx n k)))
      (t := (Finset.univ : Finset (Idx n k)).powerset.filter (fun C => 2 ≤ C.card))]
  linarith [T1, T2]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
theorem cor53K (k : ℕ) (hk : 1 ≤ k) : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (N : ℕ) (g t : ℝ), 0 < g → 0 < t →
    t * g ≤ C0 → ∀ l x : Idx N k → ℂ, b1Norm (ext l) ≤ g → b1Norm (ext x) ≤ 2 * g →
    b1Norm (ext (FK N k t l x - (Amat N k).mulVec (x - l))) ≤ (t * g / C0) * b1Norm (ext (x - l)) := by
  refine ⟨1 / KK k, by have := KK_pos k; positivity, ?_⟩
  intro n g t hg ht htg l x hl hx
  have hKK := KK_pos k
  rw [div_div_eq_mul_div, div_one]
  have hB0 : 0 ≤ b1Norm (ext (x - l)) := b1_nonneg' _
  refine b1_le_const _ _ (by positivity) fun i => ?_
  refine (per_i k hk t g ht hg htg l x hl hx i).trans (le_of_eq ?_)
  ring
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
theorem _root_.solution :
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (N : ℕ) (g t : ℝ), 0 < g → 0 < t →
    t * g ≤ C0 → ∀ l x : Idx N k → ℂ, b1Norm (ext l) ≤ g → b1Norm (ext x) ≤ 2 * g →
    b1Norm (ext (FK N k t l x - (Amat N k).mulVec (x - l))) ≤ (t * g / C0) * b1Norm (ext (x - l)) :=
  @LindbladStructLearn.Urs.cor53K
end LindbladStructLearn.Urs
