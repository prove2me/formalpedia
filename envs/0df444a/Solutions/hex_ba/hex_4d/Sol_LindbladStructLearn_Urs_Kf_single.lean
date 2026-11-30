-- Prove2me | solution 1 for LindbladStructLearn.Urs.Kf_single
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:21.909833+00:00
-- url     : https://prove2.me/submissions/24c773bb-1ee5-4ac2-a7fc-71b08841531a

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_96.hex_62.Thm_LindbladStructLearn_Mach_A1_tail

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
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma card_paulisOn (S : Finset (Fin n)) : (paulisOn S).card = 4 ^ S.card := by
  rw [paulisOn_eq_piFinset, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ S then (Finset.univ : Finset (Fin 4)) else {0}) : Finset (Fin 4)).card =
      if i ∈ S then 4 else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma mem_paulisOn_iff (S : Finset (Fin n)) (R : Pauli n) : R ∈ paulisOn S ↔ support R ⊆ S := by
  rw [paulisOn, Finset.mem_filter]; simp
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma norm_pauliAvg_le (S : Finset (Fin n)) (f : Pauli n → ℂ) (B : ℝ) (hf : ∀ R, support R ⊆ S → ‖f R‖ ≤ B) :
    ‖pauliAvg S f‖ ≤ B := by
  unfold pauliAvg
  have hc : ((paulisOn S).card : ℝ) = 4 ^ S.card := by rw [card_paulisOn]; push_cast; rfl
  rw [norm_div, norm_pow]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4, div_le_iff₀ (by positivity)]
  calc ‖∑ R ∈ paulisOn S, f R‖ ≤ ∑ R ∈ paulisOn S, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun R hR => hf R ((mem_paulisOn_iff S R).1 hR))
    _ = B * 4 ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul, hc, mul_comm]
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
lemma sum_piFinset_succ {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (Y : Finset ι) (m : ℕ)
    (g : (Fin (m + 1) → ι) → M) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Y), g w =
      ∑ i ∈ Y, ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), g (Fin.cons i w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Fin.cons p.1 p.2) (fun w => (w 0, Fin.tail w)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using hp.1
    · simpa using hp.2 l
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨hw 0, fun l => hw l.succ⟩
  · intro p _; simp
  · intro w _; simp
  · intro p _; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma pow_sum_words {ι R : Type*} [DecidableEq ι] [Ring R] (Y : Finset ι) (a : ι → R) (m : ℕ) :
    (∑ i ∈ Y, a i) ^ m =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), (List.ofFn fun l => a (w l)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, sum_piFinset_succ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma prod_ofFn_smul {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (c : Fin m → ℂ) (M : Fin m → R) :
    (List.ofFn fun l => c l • M l).prod = (∏ l, c l) • (List.ofFn M).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      smul_mul_smul_comm, mul_smul]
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma onePauli_row (p : Fin 4) (x : Bool) : ∑ y, ‖onePauli p x y‖ = 1 := by
  fin_cases p <;> cases x <;> simp [onePauli, Fintype.sum_bool]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma onePauli_col (p : Fin 4) (y : Bool) : ∑ x, ‖onePauli p x y‖ = 1 := by
  fin_cases p <;> cases y <;> simp [onePauli, Fintype.sum_bool]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma pauli_row (P : Pauli n) (x : Qubits n) : ∑ y, ‖pauliMatrix P x y‖ = 1 := by
  simp only [pauliMatrix, norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖onePauli (P i) (x i) b‖)]
  simp only [onePauli_row, Finset.prod_const_one]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma pauli_col (P : Pauli n) (y : Qubits n) : ∑ x, ‖pauliMatrix P x y‖ = 1 := by
  simp only [pauliMatrix, norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖onePauli (P i) b (y i)‖)]
  simp only [onePauli_col, Finset.prod_const_one]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_pauli (P : Pauli n) : RowB (pauliMatrix P) := fun x => (pauli_row P x).le
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_pauli (P : Pauli n) : ColB (pauliMatrix P) := fun y => (pauli_col P y).le
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_one {I : Type*} [Fintype I] [DecidableEq I] : RowB (1 : Matrix I I ℂ) := by
  intro i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Matrix.one_apply, Ne.symm h]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_one {I : Type*} [Fintype I] [DecidableEq I] : ColB (1 : Matrix I I ℂ) := by
  intro j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Matrix.one_apply, h]
  · simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_mul {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : RowB A) (hB : RowB B) :
    RowB (A * B) := by
  intro i
  calc ∑ j, ‖(A * B) i j‖ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (by simp [norm_mul])
    _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ k, ‖A i k‖ * 1 := by
        gcongr with k; exact hB k
    _ ≤ 1 := by simpa using hA i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma colB_mul {I : Type*} [Fintype I] {A B : Matrix I I ℂ} (hA : ColB A) (hB : ColB B) :
    ColB (A * B) := by
  intro j
  calc ∑ i, ‖(A * B) i j‖ ≤ ∑ i, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (by simp [norm_mul])
    _ = ∑ k, (∑ i, ‖A i k‖) * ‖B k j‖ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ ≤ ∑ k, 1 * ‖B k j‖ := by
        gcongr with k; exact hA k
    _ ≤ 1 := by simpa using hB j
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma rowB_conjTranspose {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : ColB A) : RowB Aᴴ := by
  intro i; simpa [Matrix.conjTranspose_apply] using hA i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma entry_le_of_rowB {I : Type*} [Fintype I] {A : Matrix I I ℂ} (hA : RowB A) (i j : I) :
    ‖A i j‖ ≤ 1 :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (hA i)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma linfty_le {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨c, hc⟩ : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    have h' : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ ((⟨c, hc⟩ : NNReal) : ℝ) := by
      simpa [NNReal.coe_sum] using h i
    exact NNReal.coe_le_coe.1 h'
  exact_mod_cast (NNReal.coe_le_coe.2 this)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma row_le_linfty {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (i : I) : ∑ j, ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have := Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h2 := NNReal.coe_le_coe.2 this
  push_cast at h2
  exact h2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_one_super_le : ‖(1 : Super (Qubits n) (Qubits n))‖ ≤ 1 :=
  linfty_le _ 1 zero_le_one fun i => rowB_one i
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_leftRight_le {a b : Op (Qubits n)} (ha : RowB a) (hb : ColB b) : ‖leftRight a b‖ ≤ 1 := by
  refine linfty_le _ 1 zero_le_one fun ij => ?_
  rw [Fintype.sum_prod_type]
  simp only [leftRight, norm_mul]
  calc ∑ r, ∑ s, ‖a ij.1 r‖ * ‖b s ij.2‖ = (∑ r, ‖a ij.1 r‖) * ∑ s, ‖b s ij.2‖ := by
        rw [Finset.sum_mul_sum]
    _ ≤ 1 := mul_le_one₀ (ha _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hb _)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_Lt_le (P : Pauli n × Pauli n) : ‖Lt P‖ ≤ 2 := by
  have h21r : RowB (pauliMatrix P.2 * pauliMatrix P.1) := rowB_mul (rowB_pauli _) (rowB_pauli _)
  have h21c : ColB (pauliMatrix P.2 * pauliMatrix P.1) := colB_mul (colB_pauli _) (colB_pauli _)
  unfold Lt
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have e1 := norm_leftRight_le (rowB_pauli P.1) (colB_pauli P.2)
  have e2 := norm_leftRight_le h21r (colB_one (I := Qubits n))
  have e3 := norm_leftRight_le (rowB_one (I := Qubits n)) h21c
  have e4 := norm_add_le (leftRight (pauliMatrix P.2 * pauliMatrix P.1) 1)
    (leftRight 1 (pauliMatrix P.2 * pauliMatrix P.1))
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_ntr_mul_le (Y X : Op (Qubits n)) (hY : RowB Y) (B : ℝ) (hB : 0 ≤ B)
    (hX : ∀ i j, ‖X i j‖ ≤ B) : ‖ntr (Y * X)‖ ≤ B := by
  unfold ntr
  rw [norm_div, Matrix.trace]
  have hcard : (Fintype.card (Qubits n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Qubits]
  have hc : ‖(2 : ℂ) ^ n‖ = (Fintype.card (Qubits n) : ℝ) := by
    rw [hcard, norm_pow]; norm_num
  rw [hc, div_le_iff₀ (by rw [hcard]; positivity)]
  calc ‖∑ i, (Y * X).diag i‖ ≤ ∑ i, ∑ j, ‖Y i j‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hX j i) (norm_nonneg _)
    _ = ∑ i, (∑ j, ‖Y i j‖) * B := by simp [Finset.sum_mul]
    _ ≤ ∑ _i : Qubits n, 1 * B := by gcongr with i; exact hY i
    _ = B * (Fintype.card (Qubits n) : ℝ) := by simp [mul_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma applySuper_entry_le (M : Super (Qubits n) (Qubits n)) (R : Pauli n) (i j : Qubits n) :
    ‖applySuper M (pauliMatrix R) i j‖ ≤ ‖M‖ := by
  refine le_trans ?_ (row_le_linfty M (i, j))
  rw [Fintype.sum_prod_type]
  unfold applySuper
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (entry_le_of_rowB (rowB_pauli R) r s)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_pauliAvg_le (S : Finset (Fin n)) (f : Pauli n → ℂ) (B : ℝ)
    (h : ∀ R, ‖f R‖ ≤ B) : ‖pauliAvg S f‖ ≤ B := by
  unfold pauliAvg
  rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by positivity)]
  calc ‖∑ R ∈ paulisOn S, f R‖ ≤ ∑ R ∈ paulisOn S, B := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun R _ => h R)
    _ = B * 4 ^ S.card := by rw [Finset.sum_const, card_paulisOn, nsmul_eq_mul]; push_cast; ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma norm_locFourier_le (M : Super (Qubits n) (Qubits n)) (Q : Pauli n × Pauli n) :
    ‖locFourier M Q‖ ≤ ‖M‖ := by
  unfold locFourier
  refine norm_pauliAvg_le _ _ _ fun R => ?_
  refine norm_ntr_mul_le _ _ ?_ _ (norm_nonneg _) (fun i j => applySuper_entry_le M R i j)
  unfold chi
  exact rowB_conjTranspose (colB_mul (colB_mul (colB_pauli _) (colB_pauli _)) (colB_pauli _))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
lemma LfL_apply (Q : Pauli n × Pauli n) (M : Super (Qubits n) (Qubits n)) :
    LfL Q M = locFourier M Q := rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma norm_word_le : ∀ {m : ℕ} (f : Fin m → Pauli n × Pauli n),
    ‖(List.ofFn fun l => Lt (f l)).prod‖ ≤ 2 ^ m
  | 0, _ => by simpa using (norm_one_super_le (n := n))
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (norm_Lt_le _) (norm_word_le fun l => f l.succ) (norm_nonneg _) (by norm_num)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Lsum_smul (t : ℝ) (y : ι → ℂ) (Y : Finset ι) :
    (t : ℂ) • Lsum T y Y = ∑ b ∈ Y, ((t : ℂ) * y b) • Lt (T b) := by
  unfold Lsum; rw [Finset.smul_sum]; simp_rw [smul_smul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma locFourier_pow (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (m : ℕ) :
    locFourier (((t : ℂ) • Lsum T y Y) ^ m) Q =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w := by
  rw [Lsum_smul, pow_sum_words, ← LfL_apply, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [prod_ofFn_smul (fun l => (t : ℂ) * y (w l)) (fun l => Lt (T (w l))), map_smul, LfL_apply]
  rfl
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma norm_wE_le (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (Q : Pauli n × Pauli n) {m : ℕ} (w : Fin m → ι) :
    ‖wE T t y Q w‖ ≤ ∏ l, (2 * t * ‖y (w l)‖) := by
  unfold wE
  rw [norm_mul, norm_prod]
  have h1 := (norm_locFourier_le ((List.ofFn fun l => Lt (T (w l))).prod) Q).trans
    (norm_word_le fun l => T (w l))
  have e : ∏ l, (2 * t * ‖y (w l)‖) = (∏ l, ‖(t : ℂ) * y (w l)‖) * 2 ^ m := by
    rw [mul_comm, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_hasSum (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) :
    HasSum (fun m : ℕ => ((m.factorial : ℂ))⁻¹ *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin m => Y), wE T t y Q w) (Ef T t y Y Q) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • Lsum T y Y)
  have h2 := h1.mapL (LinearMap.toContinuousLinearMap (LfL Q))
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul, LfL_apply, smul_eq_mul,
    locFourier_pow] at h2
  exact h2
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma norm_Ef_le (t : ℝ) (ht : 0 ≤ t) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) :
    ‖Ef T t y Y Q‖ ≤ Real.exp (2 * t * ∑ b ∈ Y, ‖y b‖) := by
  set r : ι → ℝ := fun b => 2 * t * ‖y b‖ with hr
  have hrs : HasSum (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m)
      (Real.exp (∑ i ∈ Y, r i)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (∑ i ∈ Y, r i)
    rw [← Real.exp_eq_exp_ℝ] at this
    have e : (fun m : ℕ => ((m.factorial : ℝ))⁻¹ * (∑ i ∈ Y, r i) ^ m) =
        fun m : ℕ => (∑ i ∈ Y, r i) ^ m / (m.factorial : ℝ) := by
      funext m; rw [div_eq_inv_mul]
    rw [e]; exact this
  have e2 : ∑ i ∈ Y, r i = 2 * t * ∑ b ∈ Y, ‖y b‖ := by rw [hr, Finset.mul_sum]
  rw [← e2]
  refine (Ef_hasSum T t y Y Q).norm_le_of_bounded hrs fun m => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  rw [Finset.sum_pow']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  exact norm_wE_le T t ht y Q w
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_differentiable (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) (b : ι) :
    Differentiable ℂ (fun z : ℂ => Ef T t (Function.update y b z) Y Q) := by
  let Lc := LinearMap.toContinuousLinearMap (LfL (n := n) Q)
  have hc : ∀ c : ι, Differentiable ℂ (fun z : ℂ => Function.update y b z c • Lt (T c)) := by
    intro c
    by_cases h : c = b
    · subst h
      simp only [Function.update_self]
      exact Differentiable.smul_const (differentiable_id : Differentiable ℂ (fun z : ℂ => z)) (Lt (T c))
    · simpa [Function.update_of_ne h] using differentiable_const (y c • Lt (T c))
  have hs : Differentiable ℂ (fun z : ℂ => ∑ c ∈ Y, Function.update y b z c • Lt (T c)) := by
    have := Differentiable.sum (u := Y) (A := fun c z => Function.update y b z c • Lt (T c))
      fun c _ => hc c
    rw [Finset.sum_fn] at this
    exact this
  have h1 : Differentiable ℂ (fun z : ℂ => (t : ℂ) • Lsum T (Function.update y b z) Y) := by
    unfold Lsum
    exact hs.const_smul (t : ℂ)
  intro z
  have h2 : DifferentiableAt ℂ NormedSpace.exp ((t : ℂ) • Lsum T (Function.update y b z) Y) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt
  exact Lc.differentiableAt.comp z (h2.comp z (h1 z))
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma restrict_eq_self {U : Finset (Fin n)} {P : Pauli n} (h : support P ⊆ U) : restrict U P = P := by
  funext i; simp only [restrict]; split_ifs with hi
  · rfl
  · by_contra hne; exact hi (h (by simp [support, Ne.symm hne, eq_comm]))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
lemma rpair_eq_self {U : Finset (Fin n)} {Q : Pauli n × Pauli n} (h : pairSupport Q ⊆ U) :
    rpair U Q = Q := by
  have h1 : support Q.1 ⊆ U := fun i hi => h (Finset.mem_union_left _ hi)
  have h2 : support Q.2 ⊆ U := fun i hi => h (Finset.mem_union_right _ hi)
  simp only [rpair, restrict_eq_self h1, restrict_eq_self h2]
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
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {α : Type*} [LinearOrder α]
lemma norm_urs_le (m : ℕ) : ∀ (E : Finset α → ℂ) (S : Finset α), S.card ≤ m →
    (∀ U ⊆ S, ‖E U‖ ≤ 2) → ‖urs E S‖ ≤ uB m := by
  induction m with
  | zero =>
    intro E S hS _
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst this; simp [urs_empty, uB]
  | succ m ih =>
    intro E S hS hE
    have hu := uB_nonneg m
    by_cases hSn : S.Nonempty
    · rw [urs_unfold E S hSn]
      set Fs := S.powerset.filter (fun V => V ≠ S ∧ S.min' hSn ∈ V) with hFs
      have hterm : ∀ V ∈ Fs, ‖urs E V * E (S \ V)‖ ≤ uB m * 2 := by
        intro V hV
        rw [hFs, Finset.mem_filter, Finset.mem_powerset] at hV
        have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
        have hVc : V.card ≤ m := by have := Finset.card_lt_card hss; omega
        rw [norm_mul]
        exact mul_le_mul (ih E V hVc fun U hU => hE U (hU.trans hV.1)) (hE _ Finset.sdiff_subset)
          (norm_nonneg _) hu
      have hcard : (Fs.card : ℝ) ≤ 2 ^ (m + 1) := by
        have h1 : Fs.card ≤ S.powerset.card := Finset.card_filter_le _ _
        rw [Finset.card_powerset] at h1
        have h2 : 2 ^ S.card ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hS
        exact_mod_cast h1.trans h2
      calc ‖E S - ∑ V ∈ Fs, urs E V * E (S \ V)‖
          ≤ ‖E S‖ + ∑ V ∈ Fs, ‖urs E V * E (S \ V)‖ :=
            (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ 2 + ∑ V ∈ Fs, uB m * 2 := add_le_add (hE S subset_rfl) (Finset.sum_le_sum hterm)
        _ = 2 + Fs.card * (uB m * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 + 2 ^ (m + 1) * (uB m * 2) := by gcongr
        _ = uB (m + 1) := by simp only [uB]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hSn
      subst hSn; rw [urs_empty, norm_zero]
      have := uB_nonneg (m + 1); exact this
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {α : Type*} [LinearOrder α]
lemma urs_differentiable (E : ℂ → Finset α → ℂ) : ∀ (S : Finset α),
    (∀ U ⊆ S, Differentiable ℂ (fun z => E z U)) → Differentiable ℂ (fun z => urs (E z) S) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hE
    by_cases hS : S.Nonempty
    · have e : (fun z => urs (E z) S) = fun z => E z S -
          ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V), urs (E z) V * E z (S \ V) := by
        funext z; rw [urs_unfold _ S hS]
      rw [e]
      refine (hE S subset_rfl).sub ?_
      have := Differentiable.sum (u := S.powerset.filter (fun V => V ≠ S ∧ S.min' hS ∈ V))
        (A := fun V z => urs (E z) V * E z (S \ V)) fun V hV => by
          rw [Finset.mem_filter, Finset.mem_powerset] at hV
          have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
          exact (ih V hss fun U hU => hE U (hU.trans hV.1)).mul (hE _ Finset.sdiff_subset)
      rw [Finset.sum_fn] at this
      exact this
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS; simp only [urs_empty]; exact differentiable_const 0
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_single_zero (t : ℝ) (y : ι → ℂ) (b : ι) (Q' : Pauli n × Pauli n) :
    Ef T t (Function.update y b 0) {b} Q' = Ef T t y ∅ Q' := by
  unfold Ef Lsum
  simp
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_single_eq (t : ℝ) (y : ι → ℂ) (b : ι) (Q' : Pauli n × Pauli n) (z : ℂ) :
    Ef T t (Function.update y b z) {b} Q' =
      LfL Q' (NormedSpace.exp (z • ((t : ℂ) • Lt (T b)))) := by
  unfold Ef Lsum
  rw [LfL_apply, Finset.sum_singleton, Function.update_self, smul_smul, smul_smul, mul_comm]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma Ef_single_hasDerivAt (t : ℝ) (y : ι → ℂ) (b : ι) (Q' : Pauli n × Pauli n) :
    HasDerivAt (fun z => Ef T t (Function.update y b z) {b} Q')
      ((t : ℂ) * locFourier (Lt (T b)) Q') 0 := by
  let Lc := LinearMap.toContinuousLinearMap (LfL (n := n) Q')
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) ((t : ℂ) • Lt (T b)) (0 : ℂ)
  have h2 := Lc.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h
  have e : (fun z => Ef T t (Function.update y b z) {b} Q') =
      (Lc ∘ fun u : ℂ => NormedSpace.exp (u • ((t : ℂ) • Lt (T b)))) := by
    funext z; rw [Ef_single_eq]; rfl
  rw [e]
  refine h2.congr_deriv ?_
  rw [zero_smul, NormedSpace.exp_zero, mul_one]
  show LfL Q' ((t : ℂ) • Lt (T b)) = _
  rw [map_smul, LfL_apply, smul_eq_mul]
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
lemma two_bound {t r : ℝ} (h : t * r ≤ 1 / 3) : Real.exp (2 * t * r) ≤ 2 := by
  have hl := Real.log_two_gt_d9
  calc Real.exp (2 * t * r) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by norm_num at hl ⊢; nlinarith)
    _ = 2 := Real.exp_log (by norm_num)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
theorem Kf_single (m : ℕ) (t : ℝ) (ht : 0 < t) (b : ι) (Q : Pauli n × Pauli n)
    (hQ : (pairSupport Q).card ≤ m) (hQne : (pairSupport Q).Nonempty) (y : ι → ℂ) (u v : ℂ)
    (hu : t * ‖u‖ ≤ 1 / 16) (hv : t * ‖v‖ ≤ 1 / 16) :
    ‖Kf T t (Function.update y b u) {b} Q - Kf T t (Function.update y b v) {b} Q -
        (t : ℂ) * locFourier (Lt (T b)) Q * (u - v)‖ ≤
      CG m * t ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  set A := locFourier (Lt (T b)) Q with hA
  set S := pairSupport Q with hSdef
  set E : ℂ → Finset (Fin n) → ℂ := fun z U => Ef T t (Function.update y b z) {b} (rpair U Q) with hEdef
  set h : ℂ → ℂ := fun z => urs (E z) S with hh
  have hhK : ∀ z, h z = Kf T t (Function.update y b z) {b} Q := fun z => rfl
  set φ : ℂ → ℂ := fun z => h z - (t : ℂ) * A * z with hφ
  set M : ℝ := uB m + 1 with hM
  have hM0 : 0 < M := by have := uB_nonneg m; rw [hM]; linarith
  
  have hAb : ‖A‖ ≤ 2 := (norm_locFourier_le _ _).trans (norm_Lt_le _)
  have hEb : ∀ z : ℂ, t * ‖z‖ ≤ 1 / 3 → ∀ U, ‖E z U‖ ≤ 2 := by
    intro z hz U
    refine (norm_Ef_le T t ht.le _ _ _).trans ?_
    rw [Finset.sum_singleton, Function.update_self]
    exact two_bound (by linarith)
  have hφb : ∀ z : ℂ, t * ‖z‖ ≤ 5 / 16 → ‖φ z‖ ≤ M := by
    intro z hz
    have h1 : ‖h z‖ ≤ uB m := norm_urs_le m (E z) S hQ fun U _ => hEb z (by linarith) U
    have h2 : ‖(t : ℂ) * A * z‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      nlinarith [norm_nonneg A, norm_nonneg z]
    calc ‖φ z‖ ≤ ‖h z‖ + ‖(t : ℂ) * A * z‖ := norm_sub_le _ _
      _ ≤ M := by rw [hM]; linarith
  
  have hEd : ∀ U, Differentiable ℂ (fun z => E z U) := fun U =>
    Ef_differentiable T t y {b} (rpair U Q) b
  have hhd : Differentiable ℂ h := urs_differentiable E S fun U _ => hEd U
  have hφd : Differentiable ℂ φ := hhd.sub (by fun_prop)
  have hφ'd : Differentiable ℂ (deriv φ) := hφd.deriv
  
  have hE0 : ∀ U ⊆ S, U.Nonempty → E 0 U = 0 := by
    intro U hU hne
    show Ef T t (Function.update y b 0) {b} (rpair U Q) = 0
    rw [Ef_single_zero, Ef_empty_rpair, if_neg]
    obtain ⟨s, hs⟩ := hne
    exact Finset.not_disjoint_iff.2 ⟨s, hs, hU hs⟩
  have hh0 : HasDerivAt h ((t : ℂ) * A) 0 := by
    have e : h = fun z => E z S -
        ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hQne ∈ V), urs (E z) V * E z (S \ V) := by
      funext z; exact urs_unfold _ S hQne
    rw [e]
    have hES : HasDerivAt (fun z => E z S) ((t : ℂ) * A) 0 := by
      have := Ef_single_hasDerivAt T t y b Q
      have eS : rpair S Q = Q := rpair_eq_self subset_rfl
      simp only [hEdef, eS]; exact this
    have hsum : HasDerivAt (fun z => ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hQne ∈ V),
        urs (E z) V * E z (S \ V)) 0 0 := by
      have := HasDerivAt.sum (u := S.powerset.filter (fun V => V ≠ S ∧ S.min' hQne ∈ V))
        (A := fun V z => urs (E z) V * E z (S \ V))
        (A' := fun V => deriv (fun z => urs (E z) V) 0 * E 0 (S \ V) +
          urs (E 0) V * deriv (fun z => E z (S \ V)) 0) (x := 0) fun V hV => by
          have h1 := ((urs_differentiable E V fun U _ => hEd U) 0).hasDerivAt
          have h2 := (hEd (S \ V) 0).hasDerivAt
          exact h1.mul h2
      have hz : ∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hQne ∈ V),
          (deriv (fun z => urs (E z) V) 0 * E 0 (S \ V) +
            urs (E 0) V * deriv (fun z => E z (S \ V)) 0) = 0 := by
        refine Finset.sum_eq_zero fun V hV => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hV
        have hss : V ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩
        have hd : (S \ V).Nonempty := Finset.sdiff_nonempty.2 (fun h => hV.2.1 (h.antisymm' hV.1) |>.elim
          |> fun x => x) |> fun x => x
        rw [hE0 (S \ V) Finset.sdiff_subset hd,
          urs_of_vanish (E 0) V fun U hU hne => hE0 U (hU.trans hV.1) hne]
        ring
      have e2 : (∑ V ∈ S.powerset.filter (fun V => V ≠ S ∧ S.min' hQne ∈ V),
          fun z => urs (E z) V * E z (S \ V)) = fun z => ∑ V ∈ S.powerset.filter
            (fun V => V ≠ S ∧ S.min' hQne ∈ V), urs (E z) V * E z (S \ V) := by
        funext z; rw [Finset.sum_apply]
      rw [e2] at this
      exact this.congr_deriv hz
    exact (hES.sub hsum).congr_deriv (by ring)
  have hφ0 : deriv φ 0 = 0 := by
    have : HasDerivAt φ ((t : ℂ) * A - (t : ℂ) * A * 1) 0 :=
      hh0.sub ((hasDerivAt_id (0 : ℂ)).const_mul ((t : ℂ) * A))
    rw [this.deriv]; ring
  
  have hρ : 0 < 1 / (8 * t) := by positivity
  have hd1 : ∀ w : ℂ, t * ‖w‖ ≤ 3 / 16 → ‖deriv φ w‖ ≤ M * (8 * t) := by
    intro w hw
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (C := M) hρ
      hφd.diffContOnCl fun z hz => by
        apply hφb
        rw [mem_sphere_iff_norm] at hz
        have : ‖z‖ ≤ ‖w‖ + 1 / (8 * t) := by
          calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
            _ = ‖w‖ + 1 / (8 * t) := by rw [hz]; ring
        have e : t * (1 / (8 * t)) = 1 / 8 := by field_simp
        nlinarith
    rwa [div_div_eq_mul_div, div_one] at this
  have hd2 : ∀ w : ℂ, t * ‖w‖ ≤ 1 / 16 → ‖deriv (deriv φ) w‖ ≤ 64 * t ^ 2 * M := by
    intro w hw
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (C := M * (8 * t)) hρ
      hφ'd.diffContOnCl fun z hz => by
        apply hd1
        rw [mem_sphere_iff_norm] at hz
        have : ‖z‖ ≤ ‖w‖ + 1 / (8 * t) := by
          calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
            _ = ‖w‖ + 1 / (8 * t) := by rw [hz]; ring
        have e : t * (1 / (8 * t)) = 1 / 8 := by field_simp
        nlinarith
    rw [div_div_eq_mul_div, div_one] at this
    calc _ ≤ M * (8 * t) * (8 * t) := this
      _ = 64 * t ^ 2 * M := by ring
  
  set R : ℝ := 1 / (16 * t) with hR
  have hmemR : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) R ↔ t * ‖z‖ ≤ 1 / 16 := by
    intro z
    rw [mem_closedBall_zero_iff, hR, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have hd1' : ∀ z : ℂ, t * ‖z‖ ≤ 1 / 16 → ‖deriv φ z‖ ≤ 64 * t ^ 2 * M * ‖z‖ := by
    intro z hz
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ) (s := Metric.closedBall (0 : ℂ) R)
      (fun x _ => hφ'd x) (fun x hx => hd2 x ((hmemR x).1 hx)) (convex_closedBall _ _)
      ((hmemR 0).2 (by simp)) ((hmemR z).2 hz)
    rwa [hφ0, sub_zero, sub_zero] at this
  
  set r : ℝ := max ‖u‖ ‖v‖ with hr
  have hr1 : t * r ≤ 1 / 16 := by rw [hr, mul_max_of_nonneg _ _ ht.le]; exact max_le hu hv
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (s := Metric.closedBall (0 : ℂ) r)
    (C := 64 * t ^ 2 * M * r)
    (fun x _ => hφd x) (fun x hx => by
      rw [mem_closedBall_zero_iff] at hx
      refine (hd1' x (by nlinarith)).trans ?_
      gcongr) (convex_closedBall _ _)
    (by rw [mem_closedBall_zero_iff]; exact le_max_right _ _)
    (by rw [mem_closedBall_zero_iff]; exact le_max_left _ _)
  have e : Kf T t (Function.update y b u) {b} Q - Kf T t (Function.update y b v) {b} Q -
      (t : ℂ) * A * (u - v) = φ u - φ v := by
    rw [← hhK, ← hhK]; simp only [hφ]; ring
  rw [e]
  have hrs : r ≤ ‖u‖ + ‖v‖ := by
    rw [hr]; exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  calc ‖φ u - φ v‖ ≤ 64 * t ^ 2 * M * r * ‖u - v‖ := hmv
    _ ≤ 64 * t ^ 2 * M * (‖u‖ + ‖v‖) * ‖u - v‖ := by gcongr
    _ = CG m * t ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by simp only [CG, hM]; ring
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (m : ℕ) (t : ℝ) (ht : 0 < t) (b : ι) (Q : Pauli n × Pauli n)
    (hQ : (pairSupport Q).card ≤ m) (hQne : (pairSupport Q).Nonempty) (y : ι → ℂ) (u v : ℂ)
    (hu : t * ‖u‖ ≤ 1 / 16) (hv : t * ‖v‖ ≤ 1 / 16),
    ‖Kf T t (Function.update y b u) {b} Q - Kf T t (Function.update y b v) {b} Q -
        (t : ℂ) * locFourier (Lt (T b)) Q * (u - v)‖ ≤
      CG m * t ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  @LindbladStructLearn.Urs.Kf_single
end LindbladStructLearn.Urs
