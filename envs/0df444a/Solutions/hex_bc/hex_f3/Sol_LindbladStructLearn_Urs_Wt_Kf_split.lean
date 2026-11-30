-- Prove2me | solution 1 for LindbladStructLearn.Urs.Wt_Kf_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:37:50.534386+00:00
-- url     : https://prove2.me/submissions/610d5435-9462-4206-9e16-2bbcf209f102

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Theorems.hex_f7.hex_19.Thm_LindbladStructLearn_Urs_Kf_add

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
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma sum_powerset_union {M : Type*} [AddCommMonoid M] {A B : Finset V} (hd : Disjoint A B)
    (g : Finset V → M) :
    ∑ Y ∈ (A ∪ B).powerset, g Y = ∑ Y1 ∈ A.powerset, ∑ Y2 ∈ B.powerset, g (Y1 ∪ Y2) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun Y => (Y ∩ A, Y ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro Y hY
    simp only [Finset.mem_product, Finset.mem_powerset] at hY ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.1]
      have : p.2 ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.1
        ((hd.symm.mono_left hp.2))
      rw [this, Finset.union_empty]
    have h2 : (p.1 ∪ p.2) ∩ B = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.2]
      have : p.1 ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left hp.1)
      rw [this, Finset.empty_union]
    simp [h1, h2]
  · intro Y hY
    simp only [Finset.mem_powerset] at hY
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hY]
  · intro p _; rfl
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
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
lemma Wt_mul2 {N Z : Finset V → ℂ} {A B : Finset V} (hd : Disjoint A B)
    (hN : ∀ A' ⊆ A, ∀ B' ⊆ B, N (A' ∪ B') = N A' * Z B') : Wt N (A ∪ B) = Wt N A * Wt Z B := by
  unfold Wt
  rw [sum_powerset_union hd, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun Y1 hY1 => Finset.sum_congr rfl fun Y2 hY2 => ?_
  rw [Finset.mem_powerset] at hY1 hY2
  have hd' : Disjoint (A \ Y1) (B \ Y2) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have e : (A ∪ B) \ (Y1 ∪ Y2) = (A \ Y1) ∪ (B \ Y2) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact Finset.disjoint_left.1 hd h1 (hY2 h)
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · exact Finset.disjoint_left.1 hd (hY1 h) h1
        · exact h2 h
  rw [e, Finset.card_union_of_disjoint hd', pow_add, hN Y1 hY1 Y2 hY2]
  ring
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
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_const_one {B : Finset ι} (hB : B.Nonempty) : Wt (fun _ => (1 : ℂ)) B = 0 := by
  unfold Wt
  have := Finset.prod_add (fun _ : ι => (1 : ℂ)) (fun _ => (-1 : ℂ)) B
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul, add_neg_cancel] at this
  rw [zero_pow (Finset.card_ne_zero.2 hB)] at this
  simp only [mul_one]
  exact this.symm
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma Wt_factor_zero (T : Finset ι → ℂ) (X X1 : Finset ι) (hX1 : X1 ⊆ X) (hne : (X \ X1).Nonempty)
    (hT : ∀ A ⊆ X1, ∀ B ⊆ X \ X1, T (A ∪ B) = T A) : Wt T X = 0 := by
  have hd : Disjoint X1 (X \ X1) := Finset.disjoint_sdiff
  have e : X = X1 ∪ (X \ X1) := (Finset.union_sdiff_of_subset hX1).symm
  rw [e, Wt_mul2 (Z := fun _ => (1 : ℂ)) hd (fun A hA B hB => by rw [hT A hA B hB, mul_one]),
    Wt_const_one hne, mul_zero]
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
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_add (f g : Finset ι → ℂ) (C : Finset ι) :
    Wt (fun Y => f Y + g Y) C = Wt f C + Wt g C := by
  unfold Wt; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {ι : Type*} [DecidableEq ι]
lemma Wt_congr (f g : Finset ι → ℂ) (C : Finset ι) (h : ∀ Y ⊆ C, f Y = g Y) :
    Wt f C = Wt g C := by
  unfold Wt
  exact Finset.sum_congr rfl fun Y hY => by rw [h Y (Finset.mem_powerset.1 hY)]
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
theorem Wt_Kf_split (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C A : Finset ι) (hAC : A ⊆ C)
    (h1 : A.Nonempty) (h2 : (C \ A).Nonempty) (hs : Sep2 T A (C \ A)) :
    Wt (fun Y => Kf T t y Y Q) C = 0 := by
  have hadd : ∀ Y ⊆ C, Kf T t y Y Q = Kf T t y (Y ∩ A) Q + Kf T t y (Y \ A) Q := by
    intro Y hY
    have e : Y = (Y ∩ A) ∪ (Y \ A) := by ext i; by_cases hi : i ∈ A <;> simp [hi]
    conv_lhs => rw [e]
    rw [Kf_add T t y _ _ (Finset.disjoint_sdiff_inter Y A |>.symm |> fun h => by
        rw [Finset.disjoint_left]; intro i hi hi'; simp at hi hi'; exact hi'.2 hi.2)
      (fun a ha b hb => hs a (Finset.mem_inter.1 ha).2 b
        (Finset.mem_sdiff.2 ⟨hY (Finset.mem_sdiff.1 hb).1, (Finset.mem_sdiff.1 hb).2⟩)) Q,
      Kf_empty, sub_zero]
  rw [Wt_congr (fun Y => Kf T t y Y Q) (fun Y => Kf T t y (Y ∩ A) Q + Kf T t y (Y \ A) Q) C
    (fun Y hY => hadd Y hY), Wt_add]
  have z1 : Wt (fun Y => Kf T t y (Y ∩ A) Q) C = 0 := by
    apply Wt_factor_zero _ C A hAC h2
    intro X hX Z hZ
    congr 1; ext i; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hi | hi, hiA⟩
      · exact ⟨hi, hiA⟩
      · exact absurd hiA (Finset.mem_sdiff.1 (hZ hi)).2
    · rintro ⟨hi, hiA⟩; exact ⟨Or.inl hi, hiA⟩
  have z2 : Wt (fun Y => Kf T t y (Y \ A) Q) C = 0 := by
    have hsub : C \ A ⊆ C := Finset.sdiff_subset
    have hne : (C \ (C \ A)).Nonempty := by
      obtain ⟨a, ha⟩ := h1; exact ⟨a, by simp [hAC ha, ha]⟩
    apply Wt_factor_zero _ C (C \ A) hsub hne
    intro X hX Z hZ
    congr 1; ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hi | hi, hiA⟩
      · exact ⟨hi, hiA⟩
      · exact absurd (Finset.mem_sdiff.1 (hZ hi)).1 (fun h => (Finset.mem_sdiff.1 (hZ hi)).2
          (Finset.mem_sdiff.2 ⟨h, hiA⟩))
    · rintro ⟨hi, hiA⟩; exact ⟨Or.inl hi, hiA⟩
  rw [z1, z2, add_zero]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
theorem _root_.solution :
    ∀ {n : ℕ} {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n) (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) (C A : Finset ι) (hAC : A ⊆ C)
    (h1 : A.Nonempty) (h2 : (C \ A).Nonempty) (hs : Sep2 T A (C \ A)),
    Wt (fun Y => Kf T t y Y Q) C = 0 :=
  @LindbladStructLearn.Urs.Wt_Kf_split
end LindbladStructLearn.Urs
