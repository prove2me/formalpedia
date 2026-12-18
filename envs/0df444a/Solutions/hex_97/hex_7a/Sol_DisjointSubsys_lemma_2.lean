-- Prove2me | solution 1 for DisjointSubsys.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:56:39.263376+00:00
-- url     : https://prove2.me/submissions/09bc25f5-e180-42d7-aab3-a87112cf2792

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
import Definitions.hex_c9.hex_ff.Def_DisjointSubsys_Subsystem
import Definitions.hex_d1.hex_c7.Def_DisjointSubsys_Diagrams
import Theorems.hex_1c.hex_7d.Thm_QAlgorithms_Papers_Independent_Dependency50_P19_haarSwap

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false


noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace L2W

open DisjointSubsys QAdvFew.PoQOracle.Supplement

/-- reindexing map on unitary groups -/
def reU (q : ℕ) : Matrix.unitaryGroup (Fin q × Fin q) ℂ →* Matrix.unitaryGroup (Fin (q * q)) ℂ where
  toFun U := ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv (U : Matrix _ _ ℂ), by
    have hU := U.2
    rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
    rw [Matrix.star_eq_conjTranspose] at hU ⊢
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]⟩
  map_one' := by
    apply Subtype.ext
    show Matrix.reindex finProdFinEquiv finProdFinEquiv (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) = 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  map_mul' U V := by
    apply Subtype.ext
    show Matrix.reindex finProdFinEquiv finProdFinEquiv (U.1 * V.1) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv U.1 *
        Matrix.reindex finProdFinEquiv finProdFinEquiv V.1
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma reU_apply (q : ℕ) (U : Matrix.unitaryGroup (Fin q × Fin q) ℂ) (i j : Fin (q * q)) :
    ((reU q U : Matrix.unitaryGroup (Fin (q * q)) ℂ) : Matrix _ _ ℂ) i j =
      (U : Matrix _ _ ℂ) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

lemma reU_continuous (q : ℕ) : Continuous (reU q) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.matrix_reindex _ _

lemma reU_surj (q : ℕ) : Function.Surjective (reU q) := by
  intro V
  refine ⟨⟨Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (V : Matrix _ _ ℂ), ?_⟩, ?_⟩
  · have hV := V.2
    rw [Matrix.mem_unitaryGroup_iff] at hV ⊢
    rw [Matrix.star_eq_conjTranspose] at hV ⊢
    simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv, hV, Matrix.submatrix_one_equiv]
  · ext i j
    simp only [reU_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]


lemma map_reU (q : ℕ) :
    Measure.map (reU q) (haarU (Fin q × Fin q)) = QAlgorithms.Schur.unitaryHaar (q * q) := by
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin (q * q)) ℂ) :=
    QAlgorithms.Schur.unitaryMeasurable (q * q)
  have hmeas : Measurable (reU q) := (reU_continuous q).measurable
  haveI : SecondCountableTopology (Matrix (Fin (q * q)) (Fin (q * q)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (q * q) → Fin (q * q) → ℂ))
  haveI : SecondCountableTopology (Matrix.unitaryGroup (Fin (q * q)) ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : Measure.IsMulLeftInvariant (Measure.map (reU q) (haarU (Fin q × Fin q))) := by
    unfold haarU
    exact isMulLeftInvariant_map (reU q).toMulHom hmeas (reU_surj q)
  unfold QAlgorithms.Schur.unitaryHaar
  symm
  rw [Measure.haarMeasure_eq_iff]
  show (Measure.map (reU q) (haarU (Fin q × Fin q))) Set.univ = 1
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

lemma integral_reU (q : ℕ) (f : Matrix.unitaryGroup (Fin (q * q)) ℂ → ℂ) (hf : Continuous f) :
    ∫ V, f V ∂(QAlgorithms.Schur.unitaryHaar (q * q)) = ∫ U, f (reU q U) ∂(haarU (Fin q × Fin q)) := by
  rw [← map_reU, integral_map (reU_continuous q).measurable.aemeasurable
    hf.aestronglyMeasurable]

lemma integral_matrix_apply {X : Type*} [MeasurableSpace X] {μ : Measure X} {m n : Type*}
    [Fintype m] [Fintype n] (F : X → m → n → ℂ) (hF : Integrable F μ) (i : m) (j : n) :
    (∫ x, F x ∂μ) i j = ∫ x, F x i j ∂μ := by
  let L : (m → n → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => n → ℂ) i)
  have := L.integral_comp_comm hF
  simpa [L] using this.symm


/-- The integrand of `haarSwap` evaluated at a reindexed gate. -/
lemma swap_integrand_entry (q : ℕ) (U : Matrix.unitaryGroup (Fin q × Fin q) ℂ)
    (y1 y2 y3 y4 : Fin q × Fin q) :
    (let V := (reU q U : Matrix (Fin (q * q)) (Fin (q * q)) ℂ)
     let T : Matrix ((Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1))
          ((Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1)) ℂ :=
        Matrix.kronecker (Matrix.kronecker V V) (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
     (Tᴴ * Matrix.kronecker (QAlgorithms.Papers.Independent.Dependency50.P19.swapSecond q q)
        (QAlgorithms.Papers.Independent.Dependency50.P19.swap (Fin 1)) * T))
      ((finProdFinEquiv y3, finProdFinEquiv y4), (0, 0)) ((finProdFinEquiv y1, finProdFinEquiv y2), (0, 0)) =
    ∑ α : Fin q × Fin q, ∑ β : Fin q × Fin q,
      (U : Matrix _ _ ℂ) α y1 * (U : Matrix _ _ ℂ) β y2 *
        conj ((U : Matrix _ _ ℂ) (α.1, β.2) y3) * conj ((U : Matrix _ _ ℂ) (β.1, α.2) y4) := by
  dsimp only
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, QAlgorithms.Papers.Independent.Dependency50.P19.swapSecond,
    QAlgorithms.Papers.Independent.Dependency50.P19.swap, reU_apply, Fin.isValue,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp_rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, if_true, and_true, mul_one]
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))))
  simp only [star_mul', Complex.star_def]
  ring


/-- the `haarSwap` integrand as a function of `V` -/
def swapF (q : ℕ) (V : Matrix.unitaryGroup (Fin (q * q)) ℂ) :
    (Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1) → (Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1) → ℂ :=
  let T : Matrix ((Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1))
          ((Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1)) ℂ :=
        Matrix.kronecker (Matrix.kronecker (V : Matrix (Fin (q*q)) (Fin (q*q)) ℂ)
          (V : Matrix (Fin (q*q)) (Fin (q*q)) ℂ)) (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
  Tᴴ * Matrix.kronecker (QAlgorithms.Papers.Independent.Dependency50.P19.swapSecond q q)
        (QAlgorithms.Papers.Independent.Dependency50.P19.swap (Fin 1)) * T

lemma swapF_entry_cont (q : ℕ) (I J : (Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1)) :
    Continuous fun V => swapF q V I J := by
  have hV : ∀ i j : Fin (q * q), Continuous fun V : Matrix.unitaryGroup (Fin (q * q)) ℂ =>
      (V : Matrix (Fin (q*q)) (Fin (q*q)) ℂ) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  simp only [swapF, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  refine continuous_finsetSum _ (fun j _ => ?_)
  refine Continuous.mul (continuous_finsetSum _ (fun k _ => ?_)) ?_
  · exact (continuous_star.comp (((hV _ _).mul (hV _ _)).mul continuous_const)).mul continuous_const
  · exact ((hV _ _).mul (hV _ _)).mul continuous_const

lemma swapF_cont (q : ℕ) : Continuous (swapF q) :=
  continuous_pi fun I => continuous_pi fun J => swapF_entry_cont q I J

theorem gate_twirl (q : ℕ) (hq : 2 ≤ q) (y1 y2 y3 y4 : Fin q × Fin q) :
    ∫ U, (∑ α : Fin q × Fin q, ∑ β : Fin q × Fin q,
      (U : Matrix _ _ ℂ) α y1 * (U : Matrix _ _ ℂ) β y2 *
        conj ((U : Matrix _ _ ℂ) (α.1, β.2) y3) * conj ((U : Matrix _ _ ℂ) (β.1, α.2) y4))
      ∂(haarU (Fin q × Fin q)) =
    ((q : ℂ) / ((q : ℂ) ^ 2 + 1)) *
      ((if y3 = y1 ∧ y4 = y2 then 1 else 0) + (if y3 = y2 ∧ y4 = y1 then 1 else 0)) := by
  have hq0 : 0 < q := by omega
  haveI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar (q * q)) := ⟨Measure.haarMeasure_self⟩
  have H := QAlgorithms.Papers.Independent.Dependency50.P19.haarSwap q q 1 hq0 hq0 one_pos
  set I : (Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1) := ((finProdFinEquiv y3, finProdFinEquiv y4), (0, 0))
  set J : (Fin (q*q) × Fin (q*q)) × (Fin 1 × Fin 1) := ((finProdFinEquiv y1, finProdFinEquiv y2), (0, 0))
  have H2 := congrArg (fun M => M I J) H
  have hint : Integrable (swapF q) (QAlgorithms.Schur.unitaryHaar (q * q)) :=
    (swapF_cont q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : (∫ V, swapF q V ∂(QAlgorithms.Schur.unitaryHaar (q * q))) I J =
      ∫ V, swapF q V I J ∂(QAlgorithms.Schur.unitaryHaar (q * q)) :=
    integral_matrix_apply _ hint I J
  have hL : (∫ V, swapF q V ∂(QAlgorithms.Schur.unitaryHaar (q * q))) I J =
      ∫ U, (∑ α : Fin q × Fin q, ∑ β : Fin q × Fin q,
      (U : Matrix _ _ ℂ) α y1 * (U : Matrix _ _ ℂ) β y2 *
        conj ((U : Matrix _ _ ℂ) (α.1, β.2) y3) * conj ((U : Matrix _ _ ℂ) (β.1, α.2) y4))
      ∂(haarU (Fin q × Fin q)) := by
    rw [key, integral_reU q _ (swapF_entry_cont q I J)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    exact swap_integrand_entry q U y1 y2 y3 y4
  rw [← hL]
  refine (show (∫ V, swapF q V ∂(QAlgorithms.Schur.unitaryHaar (q * q))) I J = _ from H2).trans ?_
  simp only [I, J, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sub_apply, QAlgorithms.Papers.Independent.Dependency50.P19.swap,
    Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, sub_self, zero_div, zero_smul, add_zero,
    Fin.isValue, and_self, if_true, mul_one, Complex.real_smul, smul_eq_mul]
  push_cast
  ring


section Layer

variable {J : Type} [Fintype J] [DecidableEq J]

/-- pair coordinates -/
abbrev PV (q : ℕ) (J : Type) := J → Fin q × Fin q

def tens {q : ℕ} (G : J → Gate q) (ψ : PV q J → ℂ) : PV q J → ℂ :=
  fun x => ∑ y, (∏ j, (G j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x j) (y j)) * ψ y

def swpair {q : ℕ} (c : Bool × Bool) (α β : Fin q × Fin q) : Fin q × Fin q :=
  (if c.1 then β.1 else α.1, if c.2 then β.2 else α.2)

def swp {q : ℕ} (c : J → Bool × Bool) (a b : PV q J) : PV q J := fun j => swpair (c j) (a j) (b j)

def Pt {q : ℕ} (c : J → Bool × Bool) (ψ : PV q J → ℂ) : ℂ :=
  ∑ a, ∑ b, ψ a * ψ b * conj (ψ (swp c a b)) * conj (ψ (swp c b a))

def pp (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1)

def wt (q : ℕ) (c : Bool × Bool) (e : Bool) : ℝ :=
  if c.1 = c.2 then (if e = c.1 then 1 else 0) else pp q

/-- single-gate fourth-moment integrand -/
def Kg {q : ℕ} (c : Bool × Bool) (U : Gate q) (z1 z2 z3 z4 : Fin q × Fin q) : ℂ :=
  ∑ α : Fin q × Fin q, ∑ β : Fin q × Fin q,
    (U : Matrix _ _ ℂ) α z1 * (U : Matrix _ _ ℂ) β z2 *
      conj ((U : Matrix _ _ ℂ) (swpair c α β) z3) * conj ((U : Matrix _ _ ℂ) (swpair c β α) z4)

def ker {q : ℕ} (e : Bool) (z1 z2 z3 z4 : Fin q × Fin q) : ℂ :=
  if e then (if z3 = z2 ∧ z4 = z1 then 1 else 0) else (if z3 = z1 ∧ z4 = z2 then 1 else 0)

lemma unit_col {q : ℕ} (U : Gate q) (z1 z3 : Fin q × Fin q) :
    ∑ α : Fin q × Fin q, (U : Matrix _ _ ℂ) α z1 * conj ((U : Matrix _ _ ℂ) α z3) =
      if z3 = z1 then 1 else 0 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h2 := congrFun (congrFun h z3) z1
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.star_apply, Matrix.one_apply] at h2
  rw [← h2]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [mul_comm]
  rfl

lemma Kg_ff {q : ℕ} (U : Gate q) (z1 z2 z3 z4 : Fin q × Fin q) :
    Kg (false, false) U z1 z2 z3 z4 = ker false z1 z2 z3 z4 := by
  have : Kg (false, false) U z1 z2 z3 z4 =
      (∑ α : Fin q × Fin q, (U : Matrix _ _ ℂ) α z1 * conj ((U : Matrix _ _ ℂ) α z3)) *
      (∑ β : Fin q × Fin q, (U : Matrix _ _ ℂ) β z2 * conj ((U : Matrix _ _ ℂ) β z4)) := by
    simp only [Kg, swpair, Bool.false_eq_true, if_false, Prod.mk.eta]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    ring
  rw [this, unit_col, unit_col]
  simp only [ker, Bool.false_eq_true, if_false]
  by_cases h1 : z3 = z1 <;> by_cases h2 : z4 = z2 <;> simp [h1, h2]

lemma Kg_tt {q : ℕ} (U : Gate q) (z1 z2 z3 z4 : Fin q × Fin q) :
    Kg (true, true) U z1 z2 z3 z4 = ker true z1 z2 z3 z4 := by
  have : Kg (true, true) U z1 z2 z3 z4 =
      (∑ α : Fin q × Fin q, (U : Matrix _ _ ℂ) α z1 * conj ((U : Matrix _ _ ℂ) α z4)) *
      (∑ β : Fin q × Fin q, (U : Matrix _ _ ℂ) β z2 * conj ((U : Matrix _ _ ℂ) β z3)) := by
    simp only [Kg, swpair, if_true, Prod.mk.eta]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
    ring
  rw [this, unit_col, unit_col]
  simp only [ker, if_true]
  by_cases h1 : z4 = z1 <;> by_cases h2 : z3 = z2 <;> simp [h1, h2]

lemma Kg_tf {q : ℕ} (U : Gate q) (z1 z2 z3 z4 : Fin q × Fin q) :
    Kg (true, false) U z1 z2 z3 z4 = Kg (false, true) U z2 z1 z3 z4 := by
  simp only [Kg, swpair, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  ring

lemma Kg_cont {q : ℕ} (c : Bool × Bool) (z1 z2 z3 z4 : Fin q × Fin q) :
    Continuous fun U : Gate q => Kg c U z1 z2 z3 z4 := by
  have hV : ∀ i j : Fin q × Fin q, Continuous fun V : Gate q =>
      (V : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  unfold Kg
  refine continuous_finsetSum _ (fun α _ => continuous_finsetSum _ (fun β _ => ?_))
  exact (((hV _ _).mul (hV _ _)).mul (Complex.continuous_conj.comp (hV _ _))).mul
    (Complex.continuous_conj.comp (hV _ _))

theorem gate_avg {q : ℕ} (hq : 2 ≤ q) (c : Bool × Bool) (z1 z2 z3 z4 : Fin q × Fin q) :
    ∫ U, Kg c U z1 z2 z3 z4 ∂(haarU (Fin q × Fin q)) =
      ∑ e : Bool, ((wt q c e : ℝ) : ℂ) * ker e z1 z2 z3 z4 := by
  obtain ⟨c1, c2⟩ := c
  cases c1 <;> cases c2
  · simp only [Kg_ff, integral_const, measure_univ, ENNReal.toReal_one, one_smul, wt,
      Fintype.sum_bool, if_true, Bool.true_eq_false, if_false]
    simp
  · have := gate_twirl q hq z1 z2 z3 z4
    simp only [Kg, swpair, Bool.false_eq_true, if_false, if_true]
    rw [this]
    simp only [wt, Fintype.sum_bool, ker, pp, Bool.false_eq_true, if_false, if_true]
    push_cast
    ring
  · have := gate_twirl q hq z2 z1 z3 z4
    simp only [Kg_tf]
    simp only [Kg, swpair, Bool.false_eq_true, if_false, if_true]
    rw [this]
    simp only [wt, Fintype.sum_bool, ker, pp, Bool.false_eq_true, if_false, if_true]
    push_cast
    ring
  · simp only [Kg_tt, integral_const, measure_univ, ENNReal.toReal_one, one_smul, wt,
      Fintype.sum_bool, if_true, Bool.true_eq_false, if_false]
    simp

instance gateSC (q : ℕ) : SecondCountableTopology (Gate q) := by
  haveI : SecondCountableTopology (Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin q × Fin q → Fin q × Fin q → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

lemma int_of_cont {q : ℕ} {f : (J → Gate q) → ℂ} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : J => haarU (Fin q × Fin q)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sum_sum_prod {q : ℕ} (F : J → (Fin q × Fin q) → (Fin q × Fin q) → ℂ) :
    ∑ a : PV q J, ∑ b : PV q J, ∏ j, F j (a j) (b j) = ∏ j, ∑ α, ∑ β, F j α β := by
  rw [show (∏ j, ∑ α, ∑ β, F j α β) = ∏ j, ∑ p : (Fin q × Fin q) × (Fin q × Fin q), F j p.1 p.2 from by
        simp_rw [Fintype.sum_prod_type]]
  rw [Fintype.prod_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ (fun ab => rfl)

lemma prod4 {ι : Type} [Fintype ι] (f1 f2 f3 f4 : ι → ℂ) :
    (∑ y, f1 y) * (∑ y, f2 y) * (∑ y, f3 y) * (∑ y, f4 y) =
      ∑ y1, ∑ y2, ∑ y3, ∑ y4, f1 y1 * f2 y2 * f3 y3 * f4 y4 := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y1 _ => ?_)
  calc _ = ∑ a, ∑ c, ∑ b, f1 y1 * f2 c * f3 b * f4 a :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, f1 y1 * f2 c * f3 b * f4 a := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma prod4' {ι : Type} [Fintype ι] (f1 f2 f3 f4 : ι → ℂ) :
    (∑ y, f1 y) * (∑ y, f2 y) * (∑ y, f3 y) * (∑ y, f4 y) =
      ∑ Y : ι × ι × ι × ι, f1 Y.1 * f2 Y.2.1 * f3 Y.2.2.1 * f4 Y.2.2.2 := by
  rw [prod4]
  simp only [Fintype.sum_prod_type]

/-- the four-fold index -/
abbrev Q4 (q : ℕ) (J : Type) := PV q J × PV q J × PV q J × PV q J

lemma Pt_tens {q : ℕ} (c : J → Bool × Bool) (G : J → Gate q) (ψ : PV q J → ℂ) :
    Pt c (tens G ψ) = ∑ Y : Q4 q J,
      (∏ j, Kg (c j) (G j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j)) *
        (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2)) := by
  have e1 : ∀ a b : PV q J, tens G ψ a * tens G ψ b * conj (tens G ψ (swp c a b)) *
      conj (tens G ψ (swp c b a)) = ∑ Y : Q4 q J,
      (∏ j, ((G j : Matrix _ _ ℂ) (a j) (Y.1 j) * (G j : Matrix _ _ ℂ) (b j) (Y.2.1 j) *
        conj ((G j : Matrix _ _ ℂ) (swpair (c j) (a j) (b j)) (Y.2.2.1 j)) *
        conj ((G j : Matrix _ _ ℂ) (swpair (c j) (b j) (a j)) (Y.2.2.2 j)))) *
        (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2)) := by
    intro a b
    simp only [tens, map_sum]
    rw [prod4']
    refine Finset.sum_congr rfl (fun Y _ => ?_)
    simp only [map_mul, map_prod, Finset.prod_mul_distrib, swp]
    ring
  unfold Pt
  simp_rw [e1]
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  simp only [← Finset.sum_mul]
  congr 1
  exact sum_sum_prod (q := q) (fun j α β => (G j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) α (Y.1 j) *
    (G j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) β (Y.2.1 j) *
    conj ((G j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (swpair (c j) α β) (Y.2.2.1 j)) *
    conj ((G j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (swpair (c j) β α) (Y.2.2.2 j)))

lemma Kg_cont' {q : ℕ} (c : Bool × Bool) (j : J) (z1 z2 z3 z4 : Fin q × Fin q) :
    Continuous fun G : J → Gate q => Kg c (G j) z1 z2 z3 z4 :=
  (Kg_cont c z1 z2 z3 z4).comp (continuous_apply j)

lemma swpair_ee {q : ℕ} (e : Bool) (z1 z2 : Fin q × Fin q) : swpair (e, e) z1 z2 = if e then z2 else z1 := by
  cases e <;> simp [swpair]

lemma ker_eq {q : ℕ} (e : Bool) (z1 z2 z3 z4 : Fin q × Fin q) :
    ker e z1 z2 z3 z4 = if z3 = swpair (e, e) z1 z2 ∧ z4 = swpair (e, e) z2 z1 then 1 else 0 := by
  cases e <;> simp [ker, swpair_ee]

lemma ker_prod {q : ℕ} (e : J → Bool) (Y : Q4 q J) :
    ∏ j, ker (e j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j) =
      if Y.2.2.1 = swp (fun j => (e j, e j)) Y.1 Y.2.1 ∧ Y.2.2.2 = swp (fun j => (e j, e j)) Y.2.1 Y.1
      then 1 else 0 := by
  simp only [ker_eq]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies, funext_iff, swp, forall_and]

lemma sum_ker {q : ℕ} (e : J → Bool) (ψ : PV q J → ℂ) :
    ∑ Y : Q4 q J, (∏ j, ker (e j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j)) *
      (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2)) = Pt (fun j => (e j, e j)) ψ := by
  simp only [ker_prod]
  simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and]
  unfold Pt
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem layer_avg {q : ℕ} (hq : 2 ≤ q) (c : J → Bool × Bool) (ψ : PV q J → ℂ) :
    ∫ G, Pt c (tens G ψ) ∂(Measure.pi fun _ : J => haarU (Fin q × Fin q)) =
      ∑ e : J → Bool, ((∏ j, wt q (c j) (e j) : ℝ) : ℂ) * Pt (fun j => (e j, e j)) ψ := by
  simp_rw [Pt_tens]
  have hint : ∀ Y : Q4 q J, Integrable (fun G : J → Gate q =>
      (∏ j, Kg (c j) (G j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j)) *
        (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2)))
      (Measure.pi fun _ : J => haarU (Fin q × Fin q)) := fun Y =>
    int_of_cont ((continuous_finsetProd _ (fun j _ => Kg_cont' (c j) j _ _ _ _)).mul continuous_const)
  rw [integral_finsetSum _ (fun Y _ => hint Y)]
  have step : ∀ Y : Q4 q J, ∫ G, (∏ j, Kg (c j) (G j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j)) *
        (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2))
        ∂(Measure.pi fun _ : J => haarU (Fin q × Fin q)) =
      ∑ e : J → Bool, ((∏ j, wt q (c j) (e j) : ℝ) : ℂ) *
        ((∏ j, ker (e j) (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j)) *
          (ψ Y.1 * ψ Y.2.1 * conj (ψ Y.2.2.1) * conj (ψ Y.2.2.2))) := by
    intro Y
    rw [integral_mul_const]
    rw [integral_fintype_prod_eq_prod (fun j U => Kg (c j) U (Y.1 j) (Y.2.1 j) (Y.2.2.1 j) (Y.2.2.2 j))]
    simp only [gate_avg hq]
    rw [Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.prod_mul_distrib]
    push_cast
    ring
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.mul_sum, sum_ker]

end Layer

end L2W



noncomputable section

namespace RB

variable {n : ℕ} [NeZero n]

def IsWall (X : Finset (Fin n)) (w : Fin n) : Prop := ¬ ((w - 1 ∈ X) ↔ (w ∈ X))
def IsStart (A : Finset (Fin n)) (w : Fin n) : Prop := w ∈ A ∧ w - 1 ∉ A
def IsEnd (A : Finset (Fin n)) (w : Fin n) : Prop := w - 1 ∈ A ∧ w ∉ A
def IsEp (A : Finset (Fin n)) (w : Fin n) : Prop := IsStart A w ∨ IsEnd A w
def Ins (A : Finset (Fin n)) (w : Fin n) : Prop := w ∈ A ∧ w - 1 ∈ A

structure IsRD (X : Finset (Fin n)) (D : Finset (Finset (Fin n))) : Prop where
  uniq : ∀ A ∈ D, ∃! w, IsStart A w
  wall : ∀ A ∈ D, ∀ w, IsEp A w → IsWall X w
  sep : ∀ A ∈ D, ∀ A' ∈ D, A ≠ A' → ∀ w, IsEp A w → ¬ IsEp A' w
  lam : ∀ A ∈ D, ∀ A' ∈ D, A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A'
  cut : ∀ w, IsWall X w → (∀ A ∈ D, ¬ IsEp A w) → ∀ A ∈ D, ¬ Ins A w

open Classical in
def RDs (X : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) := Finset.univ.filter (IsRD X)

open Classical in
def cuts (X : Finset (Fin n)) (D : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun w => IsWall X w ∧ ∀ A ∈ D, ¬ IsEp A w)

def wD (q : ℕ) (D : Finset (Finset (Fin n))) : ℝ := ∏ A ∈ D, ((q : ℝ) ^ A.card)⁻¹

def Psi (q : ℕ) (h : Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ D ∈ RDs X, wD q D * ∏ w ∈ cuts X D, h w

/-- set site `x` to membership value `v` -/
def setv (X : Finset (Fin n)) (x : Fin n) (v : Prop) [Decidable v] : Finset (Fin n) :=
  if v then insert x X else X.erase x

lemma mem_setv (X : Finset (Fin n)) (x : Fin n) (v : Prop) [Decidable v] (y : Fin n) :
    y ∈ setv X x v ↔ (if y = x then v else y ∈ X) := by
  unfold setv
  by_cases hv : v <;> by_cases hy : y = x <;> simp [hv, hy]

lemma one_ne (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

lemma add_one_ne (hn : 2 ≤ n) (x : Fin n) : x + 1 ≠ x := by
  intro h; apply one_ne hn; simpa using congrArg (· - x) h

lemma sub_one_ne (hn : 2 ≤ n) (x : Fin n) : x - 1 ≠ x := by
  intro h; apply one_ne hn
  have := congrArg (fun y => x - y) h
  simpa using this.symm


lemma sub_eq_iff' (w β : Fin n) : w - 1 = β ↔ w = β + 1 := sub_eq_iff_eq_add

/-! ## the plus move: site `β` takes the value of site `β - 1` (wall `β → β+1`) -/

section Plus
variable (X : Finset (Fin n)) (β : Fin n)

open Classical in
def Xp : Finset (Fin n) := setv X β (β - 1 ∈ X)

lemma mem_Xp (y : Fin n) : y ∈ Xp X β ↔ (if y = β then β - 1 ∈ X else y ∈ X) := by
  unfold Xp; exact mem_setv _ _ _ _

lemma wall_Xp_beta (hn : 2 ≤ n) : ¬ IsWall (Xp X β) β := by
  unfold IsWall
  rw [mem_Xp, mem_Xp, if_neg (sub_one_ne hn β), if_pos rfl]
  tauto

lemma wall_Xp_succ (hn : 2 ≤ n) (hβ : IsWall X β) :
    IsWall (Xp X β) (β + 1) ↔ ¬ IsWall X (β + 1) := by
  unfold IsWall at *
  rw [mem_Xp, mem_Xp, add_sub_cancel_right, if_pos rfl, if_neg (add_one_ne hn β)]
  tauto

lemma wall_Xp_other (w : Fin n) (h1 : w ≠ β) (h2 : w ≠ β + 1) :
    IsWall (Xp X β) w ↔ IsWall X w := by
  unfold IsWall
  rw [mem_Xp, mem_Xp, if_neg h1, if_neg (fun h => h2 ((sub_eq_iff' w β).1 h))]

open Classical in
/-- pull-back of an arc in the non-annihilating case -/
def fP (A : Finset (Fin n)) : Finset (Fin n) :=
  if IsStart A (β + 1) then insert β A else if IsEnd A (β + 1) then A.erase β else A

open Classical in
/-- push-forward of an arc -/
def gP (A : Finset (Fin n)) : Finset (Fin n) :=
  if IsStart A β then A.erase β else if IsEnd A β then insert β A else A

lemma mem_fP (A : Finset (Fin n)) (y : Fin n) (hy : y ≠ β) : y ∈ fP β A ↔ y ∈ A := by
  unfold fP; split_ifs <;> simp [hy]

lemma fP_start (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsStart (fP β A) w ↔ (if w = β then IsStart A (β + 1) else if w = β + 1 then False
      else IsStart A w) := by
  have h1 := add_one_ne hn β
  have h2 := sub_one_ne hn β
  unfold IsEp IsStart IsEnd at hA
  by_cases hw : w = β
  · subst hw
    rw [if_pos rfl]
    unfold fP IsStart IsEnd
    rw [add_sub_cancel_right]
    by_cases hs : w + 1 ∈ A ∧ w ∉ A
    · rw [if_pos hs]; simp only [Finset.mem_insert, true_or, true_and, h2, false_or]
      constructor
      · intro _; exact hs
      · intro _; tauto
    · rw [if_neg hs]
      by_cases he : w ∈ A ∧ w + 1 ∉ A
      · rw [if_pos he]; simp; tauto
      · rw [if_neg he]; tauto
  · rw [if_neg hw]
    by_cases hw2 : w = β + 1
    · subst hw2
      rw [if_pos rfl]
      unfold fP IsStart IsEnd
      rw [add_sub_cancel_right]
      split_ifs with hs he
      · simp
      · simp only [Finset.mem_erase, ne_eq, h1, not_false_eq_true, true_and, not_and, iff_false]
        intro h; exact absurd h he.2
      · simp only [iff_false, not_and, not_not]; intro h; tauto
    · rw [if_neg hw2]
      have hw3 : w - 1 ≠ β := fun h => hw2 ((sub_eq_iff' w β).1 h)
      unfold IsStart
      rw [mem_fP β A w hw, mem_fP β A (w - 1) hw3]

lemma fP_end (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsEnd (fP β A) w ↔ (if w = β then IsEnd A (β + 1) else if w = β + 1 then False
      else IsEnd A w) := by
  have h1 := add_one_ne hn β
  have h2 := sub_one_ne hn β
  unfold IsEp IsStart IsEnd at hA
  by_cases hw : w = β
  · subst hw
    rw [if_pos rfl]
    unfold fP IsStart IsEnd
    rw [add_sub_cancel_right]
    by_cases hs : w + 1 ∈ A ∧ w ∉ A
    · rw [if_pos hs]
      simp only [Finset.mem_insert, h2, false_or, true_or, not_true_eq_false, and_false]
      tauto
    · rw [if_neg hs]
      by_cases he : w ∈ A ∧ w + 1 ∉ A
      · rw [if_pos he]; simp only [Finset.mem_erase, ne_eq, h2, not_false_eq_true, true_and,
          not_true_eq_false, false_and, not_false_eq_true, and_true]
        constructor
        · intro _; exact he
        · intro _; tauto
      · rw [if_neg he]; tauto
  · rw [if_neg hw]
    by_cases hw2 : w = β + 1
    · subst hw2
      rw [if_pos rfl]
      unfold fP IsStart IsEnd
      rw [add_sub_cancel_right]
      split_ifs with hs he
      · simp; tauto
      · simp
      · simp only [iff_false, not_and, not_not]; intro h; tauto
    · rw [if_neg hw2]
      have hw3 : w - 1 ≠ β := fun h => hw2 ((sub_eq_iff' w β).1 h)
      unfold IsEnd
      rw [mem_fP β A w hw, mem_fP β A (w - 1) hw3]

lemma fP_ep (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsEp (fP β A) w ↔ (if w = β then IsEp A (β + 1) else if w = β + 1 then False
      else IsEp A w) := by
  unfold IsEp
  rw [fP_start β hn A hA, fP_end β hn A hA]
  split_ifs <;> simp

lemma mem_fP_beta (A : Finset (Fin n)) (hA : ¬ IsEp A β) : β ∈ fP β A ↔ β + 1 ∈ A := by
  unfold IsEp IsStart IsEnd at hA
  unfold fP IsStart IsEnd
  rw [add_sub_cancel_right]
  split_ifs with hs he
  · simp only [Finset.mem_insert, true_or, true_iff]; exact hs.1
  · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]; exact he.2
  · tauto

lemma gP_fP (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) : gP β (fP β A) = A := by
  have hs := fP_start β hn A hA β
  have he := fP_end β hn A hA β
  rw [if_pos rfl] at hs he
  unfold gP
  by_cases h1 : IsStart A (β + 1)
  · rw [if_pos (hs.2 h1)]
    unfold fP; rw [if_pos h1]
    apply Finset.erase_insert
    unfold IsStart at h1; rw [add_sub_cancel_right] at h1; exact h1.2
  · rw [if_neg (fun h => h1 (hs.1 h))]
    by_cases h2 : IsEnd A (β + 1)
    · rw [if_pos (he.2 h2)]
      unfold fP; rw [if_neg h1, if_pos h2]
      apply Finset.insert_erase
      unfold IsEnd at h2; rw [add_sub_cancel_right] at h2; exact h2.1
    · rw [if_neg (fun h => h2 (he.1 h))]
      unfold fP; rw [if_neg h1, if_neg h2]

theorem pullP_valid (hn : 2 ≤ n) (hβ : IsWall X β) (h1 : ¬ IsWall X (β + 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xp X β) D) : IsRD X (D.image (fP β)) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD.wall A hA β h)
  have hW1 : IsWall (Xp X β) (β + 1) := (wall_Xp_succ X β hn hβ).2 h1
  constructor
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨w₀, hw₀, hu⟩ := hD.uniq A hA
    have hS := fP_start β hn A (hF1 A hA)
    by_cases hw : w₀ = β + 1
    · subst hw
      refine ⟨β, ?_, ?_⟩
      · show IsStart (fP β A) β
        rw [hS, if_pos rfl]; exact hw₀
      · intro w hw'
        rw [hS] at hw'
        split_ifs at hw' with h2 h3
        · exact h2
        · exact absurd (hu w hw') h3
    · have hb : w₀ ≠ β := fun h => hF1 A hA (h ▸ Or.inl hw₀)
      refine ⟨w₀, ?_, ?_⟩
      · show IsStart (fP β A) w₀
        rw [hS, if_neg hb, if_neg hw]; exact hw₀
      · intro w hw'
        rw [hS] at hw'
        split_ifs at hw' with h2 h3
        · exact absurd (hu _ hw').symm hw
        · exact hu w hw'
  · intro B hB w hw
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    rw [fP_ep β hn A (hF1 A hA)] at hw
    split_ifs at hw with h2 h3
    · exact h2 ▸ hβ
    · exact (wall_Xp_other X β w h2 h3).1 (hD.wall A hA w hw)
  · intro B hB B' hB' hne w hw hw'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hB'
    have hne' : A ≠ A' := fun h => hne (h ▸ rfl)
    rw [fP_ep β hn A (hF1 A hA)] at hw
    rw [fP_ep β hn A' (hF1 A' hA')] at hw'
    split_ifs at hw hw' with h2 h3
    · exact hD.sep A hA A' hA' hne' _ hw hw'
    · exact hD.sep A hA A' hA' hne' _ hw hw'
  · intro B hB B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hB'
    have key : ∀ y, y ∈ fP β A ↔ (if y = β then β + 1 ∈ A else y ∈ A) := by
      intro y; split_ifs with hy
      · subst hy; exact mem_fP_beta y A (hF1 A hA)
      · exact mem_fP β A y hy
    have key' : ∀ y, y ∈ fP β A' ↔ (if y = β then β + 1 ∈ A' else y ∈ A') := by
      intro y; split_ifs with hy
      · subst hy; exact mem_fP_beta y A' (hF1 A' hA')
      · exact mem_fP β A' y hy
    rcases hD.lam A hA A' hA' with h | h | h
    · left; intro y hy; rw [key] at hy; rw [key']; split_ifs at hy ⊢ <;> exact h hy
    · right; left; intro y hy; rw [key'] at hy; rw [key]; split_ifs at hy ⊢ <;> exact h hy
    · right; right
      rw [Finset.disjoint_left]
      intro y hy hy'
      rw [key] at hy; rw [key'] at hy'
      split_ifs at hy hy' <;> exact Finset.disjoint_left.1 h hy hy'
  · intro w hw hcut B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    by_cases h2 : w = β
    · subst h2
      have hc : ∀ A' ∈ D, ¬ IsEp A' (w + 1) := by
        intro A' hA' h
        exact hcut (fP w A') (Finset.mem_image_of_mem _ hA')
          ((fP_ep w hn A' (hF1 A' hA') w).2 (by rw [if_pos rfl]; exact h))
      have hnin := hD.cut (w + 1) hW1 hc A hA
      have hnep := hc A hA
      unfold Ins at hnin ⊢
      rw [add_sub_cancel_right] at hnin
      rw [mem_fP_beta w A (hF1 A hA)]
      intro ⟨hb, _⟩
      apply hnep
      left; unfold IsStart; rw [add_sub_cancel_right]
      exact ⟨hb, fun h => hnin ⟨hb, h⟩⟩
    · by_cases h3 : w = β + 1
      · exact absurd (h3 ▸ hw) h1
      · have hwp : IsWall (Xp X β) w := (wall_Xp_other X β w h2 h3).2 hw
        have hc : ∀ A' ∈ D, ¬ IsEp A' w := by
          intro A' hA' h
          exact hcut (fP β A') (Finset.mem_image_of_mem _ hA')
            ((fP_ep β hn A' (hF1 A' hA') w).2 (by rw [if_neg h2, if_neg h3]; exact h))
        have hnin := hD.cut w hwp hc A hA
        have hw3 : w - 1 ≠ β := fun h => h3 ((sub_eq_iff' w β).1 h)
        unfold Ins at hnin ⊢
        rw [mem_fP β A w h2, mem_fP β A (w - 1) hw3]
        exact hnin

lemma ep_single (hn : 2 ≤ n) (x w : Fin n) : IsEp {x} w ↔ (w = x ∨ w = x + 1) := by
  unfold IsEp IsStart IsEnd
  simp only [Finset.mem_singleton]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · left; exact h
    · right; exact (sub_eq_iff' w x).1 h
  · rintro (h | h)
    · left; refine ⟨h, ?_⟩; subst h; exact sub_one_ne hn w
    · right; refine ⟨(sub_eq_iff' w x).2 h, ?_⟩; subst h; exact add_one_ne hn x

lemma start_single (hn : 2 ≤ n) (x w : Fin n) : IsStart {x} w ↔ w = x := by
  unfold IsStart
  simp only [Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h; subst h; exact ⟨rfl, sub_one_ne hn w⟩

lemma ins_single (hn : 2 ≤ n) (x w : Fin n) : ¬ Ins {x} w := by
  unfold Ins
  simp only [Finset.mem_singleton]
  rintro ⟨h1, h2⟩
  subst h1; exact sub_one_ne hn w h2

theorem pullP2_valid (hn : 2 ≤ n) (hβ : IsWall X β) (h1 : IsWall X (β + 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xp X β) D) : IsRD X (insert {β} D) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD.wall A hA β h)
  have hW1 : ¬ IsWall (Xp X β) (β + 1) := fun h => (wall_Xp_succ X β hn hβ).1 h h1
  have hF2 : ∀ A ∈ D, ¬ IsEp A (β + 1) := fun A hA h => hW1 (hD.wall A hA _ h)
  constructor
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ⟨β, (start_single hn β β).2 rfl, fun w hw => (start_single hn β w).1 hw⟩
    · exact hD.uniq B hB
  · intro B hB w hw
    rcases Finset.mem_insert.1 hB with rfl | hB
    · rcases (ep_single hn β w).1 hw with rfl | rfl
      · exact hβ
      · exact h1
    · have h2 : w ≠ β := fun h => hF1 B hB (h ▸ hw)
      have h3 : w ≠ β + 1 := fun h => hF2 B hB (h ▸ hw)
      exact (wall_Xp_other X β w h2 h3).1 (hD.wall B hB w hw)
  · intro B hB B' hB' hne w hw hw'
    rcases Finset.mem_insert.1 hB with rfl | hBD <;> rcases Finset.mem_insert.1 hB' with rfl | hBD'
    · exact hne rfl
    · rcases (ep_single hn β w).1 hw with h | h
      · exact hF1 B' hBD' (h ▸ hw')
      · exact hF2 B' hBD' (h ▸ hw')
    · rcases (ep_single hn β w).1 hw' with h | h
      · exact hF1 B hBD (h ▸ hw)
      · exact hF2 B hBD (h ▸ hw)
    · exact hD.sep B hBD B' hBD' hne w hw hw'
  · intro B hB B' hB'
    rcases Finset.mem_insert.1 hB with rfl | hB <;> rcases Finset.mem_insert.1 hB' with rfl | hB'
    · left; exact le_rfl
    · by_cases hb : β ∈ B'
      · left; simpa using hb
      · right; right; simpa using hb
    · by_cases hb : β ∈ B
      · right; left; simpa using hb
      · right; right; rw [Finset.disjoint_singleton_right]; exact hb
    · exact hD.lam B hB B' hB'
  · intro w hw hcut B hB
    have h2 : w ≠ β := fun h => hcut {β} (Finset.mem_insert_self _ _) ((ep_single hn β w).2 (Or.inl h))
    have h3 : w ≠ β + 1 := fun h =>
      hcut {β} (Finset.mem_insert_self _ _) ((ep_single hn β w).2 (Or.inr h))
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ins_single hn β w
    · exact hD.cut w ((wall_Xp_other X β w h2 h3).2 hw)
        (fun A hA => hcut A (Finset.mem_insert_of_mem hA)) B hB

end Plus

/-! ## the minus move: site `β - 1` takes the value of site `β` (wall `β → β-1`) -/

section Minus
variable (X : Finset (Fin n)) (β : Fin n)

open Classical in
def Xm : Finset (Fin n) := setv X (β - 1) (β ∈ X)

lemma mem_Xm (y : Fin n) : y ∈ Xm X β ↔ (if y = β - 1 then β ∈ X else y ∈ X) := by
  unfold Xm; exact mem_setv _ _ _ _

lemma sub_one_inj (w β : Fin n) : w - 1 = β - 1 ↔ w = β := sub_left_inj

lemma wall_Xm_beta (hn : 2 ≤ n) : ¬ IsWall (Xm X β) β := by
  unfold IsWall
  rw [mem_Xm, mem_Xm, if_pos rfl, if_neg (fun h => sub_one_ne hn β h.symm)]
  tauto

lemma wall_Xm_pred (hn : 2 ≤ n) (hβ : IsWall X β) :
    IsWall (Xm X β) (β - 1) ↔ ¬ IsWall X (β - 1) := by
  unfold IsWall at *
  rw [mem_Xm, mem_Xm, if_pos rfl, if_neg (fun h => sub_one_ne hn (β - 1) h)]
  tauto

lemma wall_Xm_other (w : Fin n) (h1 : w ≠ β) (h2 : w ≠ β - 1) :
    IsWall (Xm X β) w ↔ IsWall X w := by
  unfold IsWall
  rw [mem_Xm, mem_Xm, if_neg h2, if_neg (fun h => h1 ((sub_one_inj w β).1 h))]

open Classical in
def fM (A : Finset (Fin n)) : Finset (Fin n) :=
  if IsEnd A (β - 1) then insert (β - 1) A else if IsStart A (β - 1) then A.erase (β - 1) else A

open Classical in
def gM (A : Finset (Fin n)) : Finset (Fin n) :=
  if IsEnd A β then A.erase (β - 1) else if IsStart A β then insert (β - 1) A else A

lemma mem_fM (A : Finset (Fin n)) (y : Fin n) (hy : y ≠ β - 1) : y ∈ fM β A ↔ y ∈ A := by
  unfold fM; split_ifs <;> simp [hy]

lemma fM_start (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsStart (fM β A) w ↔ (if w = β then IsStart A (β - 1) else if w = β - 1 then False
      else IsStart A w) := by
  have h2 : β - 1 ≠ β := sub_one_ne hn β
  have h3 : β - 1 - 1 ≠ β - 1 := sub_one_ne hn (β - 1)
  unfold IsEp IsStart IsEnd at hA
  by_cases hw : w = β
  · subst hw
    rw [if_pos rfl]
    unfold fM IsStart IsEnd
    split_ifs with he hs
    · simp only [Finset.mem_insert, true_or, not_true_eq_false, and_false, false_iff]; tauto
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true,
        (fun h => h2 h.symm : ¬ w = w - 1), true_and]
      constructor
      · intro _; exact hs
      · intro _; tauto
    · tauto
  · rw [if_neg hw]
    by_cases hw2 : w = β - 1
    · subst hw2
      rw [if_pos rfl]
      unfold fM IsStart IsEnd
      split_ifs with he hs
      · simp only [Finset.mem_insert, true_or, true_and, not_or, iff_false, not_and, not_not]
        intro _; exact he.1
      · simp
      · simp only [iff_false, not_and, not_not]; intro h; tauto
    · rw [if_neg hw2]
      have hw3 : w - 1 ≠ β - 1 := fun h => hw ((sub_one_inj w β).1 h)
      unfold IsStart
      rw [mem_fM β A w hw2, mem_fM β A (w - 1) hw3]

lemma fM_end (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsEnd (fM β A) w ↔ (if w = β then IsEnd A (β - 1) else if w = β - 1 then False
      else IsEnd A w) := by
  have h2 : β - 1 ≠ β := sub_one_ne hn β
  have h3 : β - 1 - 1 ≠ β - 1 := sub_one_ne hn (β - 1)
  unfold IsEp IsStart IsEnd at hA
  by_cases hw : w = β
  · subst hw
    rw [if_pos rfl]
    unfold fM IsStart IsEnd
    split_ifs with he hs
    · simp only [Finset.mem_insert, true_or, true_and, (fun h => h2 h.symm : ¬ w = w - 1), false_or]
      constructor
      · intro _; exact he
      · intro _; tauto
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]; tauto
    · tauto
  · rw [if_neg hw]
    by_cases hw2 : w = β - 1
    · subst hw2
      rw [if_pos rfl]
      unfold fM IsStart IsEnd
      split_ifs with he hs
      · simp
      · simp only [Finset.mem_erase, ne_eq, h3, not_false_eq_true, true_and, iff_false, not_and,
          not_not]
        intro h; exact absurd h hs.2
      · simp only [iff_false, not_and, not_not]; intro h; tauto
    · rw [if_neg hw2]
      have hw3 : w - 1 ≠ β - 1 := fun h => hw ((sub_one_inj w β).1 h)
      unfold IsEnd
      rw [mem_fM β A w hw2, mem_fM β A (w - 1) hw3]

lemma fM_ep (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) (w : Fin n) :
    IsEp (fM β A) w ↔ (if w = β then IsEp A (β - 1) else if w = β - 1 then False
      else IsEp A w) := by
  unfold IsEp
  rw [fM_start β hn A hA, fM_end β hn A hA]
  split_ifs <;> simp

lemma mem_fM_pred (A : Finset (Fin n)) : β - 1 ∈ fM β A ↔ β - 1 - 1 ∈ A := by
  unfold fM IsStart IsEnd
  split_ifs with he hs
  · simp only [Finset.mem_insert, true_or, true_iff]; exact he.1
  · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]; exact hs.2
  · tauto

lemma gM_fM (hn : 2 ≤ n) (A : Finset (Fin n)) (hA : ¬ IsEp A β) : gM β (fM β A) = A := by
  have hs := fM_start β hn A hA β
  have he := fM_end β hn A hA β
  rw [if_pos rfl] at hs he
  unfold gM
  by_cases h1 : IsEnd A (β - 1)
  · rw [if_pos (he.2 h1)]
    unfold fM; rw [if_pos h1]
    apply Finset.erase_insert
    exact h1.2
  · rw [if_neg (fun h => h1 (he.1 h))]
    by_cases h2 : IsStart A (β - 1)
    · rw [if_pos (hs.2 h2)]
      unfold fM; rw [if_neg h1, if_pos h2]
      apply Finset.insert_erase
      exact h2.1
    · rw [if_neg (fun h => h2 (hs.1 h))]
      unfold fM; rw [if_neg h1, if_neg h2]

theorem pullM_valid (hn : 2 ≤ n) (hβ : IsWall X β) (h1 : ¬ IsWall X (β - 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xm X β) D) : IsRD X (D.image (fM β)) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD.wall A hA β h)
  have hW1 : IsWall (Xm X β) (β - 1) := (wall_Xm_pred X β hn hβ).2 h1
  constructor
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨w₀, hw₀, hu⟩ := hD.uniq A hA
    have hS := fM_start β hn A (hF1 A hA)
    by_cases hw : w₀ = β - 1
    · subst hw
      refine ⟨β, ?_, ?_⟩
      · show IsStart (fM β A) β
        rw [hS, if_pos rfl]; exact hw₀
      · intro w hw'
        rw [hS] at hw'
        split_ifs at hw' with h2 h3
        · exact h2
        · exact absurd (hu w hw') h3
    · have hb : w₀ ≠ β := fun h => hF1 A hA (h ▸ Or.inl hw₀)
      refine ⟨w₀, ?_, ?_⟩
      · show IsStart (fM β A) w₀
        rw [hS, if_neg hb, if_neg hw]; exact hw₀
      · intro w hw'
        rw [hS] at hw'
        split_ifs at hw' with h2 h3
        · exact absurd (hu _ hw').symm hw
        · exact hu w hw'
  · intro B hB w hw
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    rw [fM_ep β hn A (hF1 A hA)] at hw
    split_ifs at hw with h2 h3
    · exact h2 ▸ hβ
    · exact (wall_Xm_other X β w h2 h3).1 (hD.wall A hA w hw)
  · intro B hB B' hB' hne w hw hw'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hB'
    have hne' : A ≠ A' := fun h => hne (h ▸ rfl)
    rw [fM_ep β hn A (hF1 A hA)] at hw
    rw [fM_ep β hn A' (hF1 A' hA')] at hw'
    split_ifs at hw hw' with h2 h3
    · exact hD.sep A hA A' hA' hne' _ hw hw'
    · exact hD.sep A hA A' hA' hne' _ hw hw'
  · intro B hB B' hB'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hB'
    have key : ∀ y, y ∈ fM β A ↔ (if y = β - 1 then β - 1 - 1 ∈ A else y ∈ A) := by
      intro y; split_ifs with hy
      · subst hy; exact mem_fM_pred β A
      · exact mem_fM β A y hy
    have key' : ∀ y, y ∈ fM β A' ↔ (if y = β - 1 then β - 1 - 1 ∈ A' else y ∈ A') := by
      intro y; split_ifs with hy
      · subst hy; exact mem_fM_pred β A'
      · exact mem_fM β A' y hy
    rcases hD.lam A hA A' hA' with h | h | h
    · left; intro y hy; rw [key] at hy; rw [key']; split_ifs at hy ⊢ <;> exact h hy
    · right; left; intro y hy; rw [key'] at hy; rw [key]; split_ifs at hy ⊢ <;> exact h hy
    · right; right
      rw [Finset.disjoint_left]
      intro y hy hy'
      rw [key] at hy; rw [key'] at hy'
      split_ifs at hy hy' <;> exact Finset.disjoint_left.1 h hy hy'
  · intro w hw hcut B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
    by_cases h2 : w = β
    · subst h2
      have hc : ∀ A' ∈ D, ¬ IsEp A' (w - 1) := by
        intro A' hA' h
        exact hcut (fM w A') (Finset.mem_image_of_mem _ hA')
          ((fM_ep w hn A' (hF1 A' hA') w).2 (by rw [if_pos rfl]; exact h))
      have hnin := hD.cut (w - 1) hW1 hc A hA
      have hnep := hc A hA
      have hnepw := hF1 A hA
      unfold Ins at hnin ⊢
      unfold IsEp IsStart IsEnd at hnep hnepw
      rw [mem_fM_pred w A, mem_fM w A w (fun h => sub_one_ne hn w h.symm)]
      tauto
    · by_cases h3 : w = β - 1
      · exact absurd (h3 ▸ hw) h1
      · have hwp : IsWall (Xm X β) w := (wall_Xm_other X β w h2 h3).2 hw
        have hc : ∀ A' ∈ D, ¬ IsEp A' w := by
          intro A' hA' h
          exact hcut (fM β A') (Finset.mem_image_of_mem _ hA')
            ((fM_ep β hn A' (hF1 A' hA') w).2 (by rw [if_neg h2, if_neg h3]; exact h))
        have hnin := hD.cut w hwp hc A hA
        have hw3 : w - 1 ≠ β - 1 := fun h => h2 ((sub_one_inj w β).1 h)
        unfold Ins at hnin ⊢
        rw [mem_fM β A w h3, mem_fM β A (w - 1) hw3]
        exact hnin

theorem pullM2_valid (hn : 2 ≤ n) (hβ : IsWall X β) (h1 : IsWall X (β - 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xm X β) D) : IsRD X (insert {β - 1} D) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD.wall A hA β h)
  have hW1 : ¬ IsWall (Xm X β) (β - 1) := fun h => (wall_Xm_pred X β hn hβ).1 h h1
  have hF2 : ∀ A ∈ D, ¬ IsEp A (β - 1) := fun A hA h => hW1 (hD.wall A hA _ h)
  have hb1 : β - 1 + 1 = β := sub_add_cancel β 1
  constructor
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ⟨β - 1, (start_single hn _ _).2 rfl, fun w hw => (start_single hn _ w).1 hw⟩
    · exact hD.uniq B hB
  · intro B hB w hw
    rcases Finset.mem_insert.1 hB with rfl | hB
    · rcases (ep_single hn (β - 1) w).1 hw with h | h
      · exact h ▸ h1
      · rw [hb1] at h; exact h ▸ hβ
    · have h2 : w ≠ β := fun h => hF1 B hB (h ▸ hw)
      have h3 : w ≠ β - 1 := fun h => hF2 B hB (h ▸ hw)
      exact (wall_Xm_other X β w h2 h3).1 (hD.wall B hB w hw)
  · intro B hB B' hB' hne w hw hw'
    rcases Finset.mem_insert.1 hB with rfl | hBD <;> rcases Finset.mem_insert.1 hB' with rfl | hBD'
    · exact hne rfl
    · rcases (ep_single hn (β - 1) w).1 hw with h | h
      · exact hF2 B' hBD' (h ▸ hw')
      · rw [hb1] at h; exact hF1 B' hBD' (h ▸ hw')
    · rcases (ep_single hn (β - 1) w).1 hw' with h | h
      · exact hF2 B hBD (h ▸ hw)
      · rw [hb1] at h; exact hF1 B hBD (h ▸ hw)
    · exact hD.sep B hBD B' hBD' hne w hw hw'
  · intro B hB B' hB'
    rcases Finset.mem_insert.1 hB with rfl | hB <;> rcases Finset.mem_insert.1 hB' with rfl | hB'
    · left; exact le_rfl
    · by_cases hb : β - 1 ∈ B'
      · left; simpa using hb
      · right; right; simpa using hb
    · by_cases hb : β - 1 ∈ B
      · right; left; simpa using hb
      · right; right; rw [Finset.disjoint_singleton_right]; exact hb
    · exact hD.lam B hB B' hB'
  · intro w hw hcut B hB
    have h3 : w ≠ β - 1 := fun h =>
      hcut {β - 1} (Finset.mem_insert_self _ _) ((ep_single hn _ w).2 (Or.inl h))
    have h2 : w ≠ β := fun h =>
      hcut {β - 1} (Finset.mem_insert_self _ _) ((ep_single hn _ w).2 (Or.inr (by rw [hb1]; exact h)))
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ins_single hn _ w
    · exact hD.cut w ((wall_Xm_other X β w h2 h3).2 hw)
        (fun A hA => hcut A (Finset.mem_insert_of_mem hA)) B hB

end Minus

/-! ## weights and cut sets under the pull-backs -/

section Wt
variable (X : Finset (Fin n)) (β : Fin n)

lemma fP_eq_self (A : Finset (Fin n)) (h : ¬ IsEp A (β + 1)) : fP β A = A := by
  unfold fP IsEp at *; rw [if_neg (fun h' => h (Or.inl h')), if_neg (fun h' => h (Or.inr h'))]

lemma card_fP_start (A : Finset (Fin n)) (h : IsStart A (β + 1)) : (fP β A).card = A.card + 1 := by
  unfold fP; rw [if_pos h]
  apply Finset.card_insert_of_notMem
  have := h.2; rwa [add_sub_cancel_right] at this

lemma card_fP_end (A : Finset (Fin n)) (h : IsEnd A (β + 1)) (hs : ¬ IsStart A (β + 1)) :
    (fP β A).card + 1 = A.card := by
  unfold fP; rw [if_neg hs, if_pos h]
  apply Finset.card_erase_add_one
  have := h.1; rwa [add_sub_cancel_right] at this

lemma wD_image (q : ℕ) (D : Finset (Finset (Fin n))) (f : Finset (Fin n) → Finset (Fin n))
    (hf : Set.InjOn f D) : wD q (D.image f) = ∏ A ∈ D, ((q : ℝ) ^ (f A).card)⁻¹ := by
  unfold wD; rw [Finset.prod_image hf]

lemma cuts_eq_of (X Y : Finset (Fin n)) (D E : Finset (Finset (Fin n))) (C : Finset (Fin n))
    (h : ∀ w, (IsWall Y w ∧ ∀ A ∈ E, ¬ IsEp A w) ↔ w ∈ C) : cuts Y E = C := by
  ext w; unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h w

lemma fM_eq_self (A : Finset (Fin n)) (h : ¬ IsEp A (β - 1)) : fM β A = A := by
  unfold fM IsEp at *; rw [if_neg (fun h' => h (Or.inr h')), if_neg (fun h' => h (Or.inl h'))]

lemma card_fM_end' (A : Finset (Fin n)) (h : IsEnd A (β - 1)) : (fM β A).card = A.card + 1 := by
  unfold fM; rw [if_pos h]
  exact Finset.card_insert_of_notMem h.2

lemma card_fM_start' (A : Finset (Fin n)) (h : IsStart A (β - 1)) (he : ¬ IsEnd A (β - 1)) :
    (fM β A).card + 1 = A.card := by
  unfold fM; rw [if_neg he, if_pos h]
  exact Finset.card_erase_add_one h.1

open Classical in
theorem relP1 (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h1 : ¬ IsWall X (β + 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xp X β) D) (h : Fin n → ℝ) :
    (β ∈ cuts X (D.image (fP β)) → wD q D = wD q (D.image (fP β)) ∧
      ∏ w ∈ cuts (Xp X β) D, h w = h (β + 1) * ∏ w ∈ (cuts X (D.image (fP β))).erase β, h w) ∧
    (β ∉ cuts X (D.image (fP β)) → ∏ w ∈ cuts (Xp X β) D, h w = ∏ w ∈ cuts X (D.image (fP β)), h w ∧
      wD q D = if (∃ A ∈ D.image (fP β), IsStart A β) then q * wD q (D.image (fP β))
        else wD q (D.image (fP β)) / q) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD.wall A hA β h)
  have hW1 : IsWall (Xp X β) (β + 1) := (wall_Xp_succ X β hn hβ).2 h1
  have hinj : Set.InjOn (fP β) D := fun A hA A' hA' he => by
    rw [← gP_fP β hn A (hF1 A hA), ← gP_fP β hn A' (hF1 A' hA'), he]
  set E := D.image (fP β) with hE
  have hepE : ∀ w, (∀ B ∈ E, ¬ IsEp B w) ↔ (if w = β then ∀ A ∈ D, ¬ IsEp A (β + 1)
      else if w = β + 1 then True else ∀ A ∈ D, ¬ IsEp A w) := by
    intro w
    simp only [hE, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    split_ifs with h2 h3
    · subst h2
      constructor
      · intro H A hA hA'; exact H A hA ((fP_ep w hn A (hF1 A hA) w).2 (by rw [if_pos rfl]; exact hA'))
      · intro H A hA hA'; rw [fP_ep w hn A (hF1 A hA) w, if_pos rfl] at hA'; exact H A hA hA'
    · subst h3
      simp only [iff_true]
      intro A hA hA'
      rw [fP_ep β hn A (hF1 A hA), if_neg h2, if_pos rfl] at hA'; exact hA'
    · constructor
      · intro H A hA hA'
        exact H A hA ((fP_ep β hn A (hF1 A hA) w).2 (by rw [if_neg h2, if_neg h3]; exact hA'))
      · intro H A hA hA'; rw [fP_ep β hn A (hF1 A hA), if_neg h2, if_neg h3] at hA'; exact H A hA hA'
  have hcutβ : β ∈ cuts X E ↔ ∀ A ∈ D, ¬ IsEp A (β + 1) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hepE β, if_pos rfl]; exact ⟨fun h => h.2, fun h => ⟨hβ, h⟩⟩
  have hcutw : ∀ w, w ≠ β → w ≠ β + 1 → (w ∈ cuts X E ↔ w ∈ cuts (Xp X β) D) := by
    intro w h2 h3
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hepE w, if_neg h2, if_neg h3, wall_Xp_other X β w h2 h3]
  have hcutb1 : β + 1 ∉ cuts X E := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro h; exact absurd h h1
  have hcutb' : β ∉ cuts (Xp X β) D := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro h; exact absurd h (wall_Xp_beta X β hn)
  have hcutb1' : β + 1 ∈ cuts (Xp X β) D ↔ ∀ A ∈ D, ¬ IsEp A (β + 1) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hW1, h⟩⟩
  have hb1 : β + 1 ≠ β := add_one_ne hn β
  constructor
  · intro hc
    have hc' := hcutβ.1 hc
    constructor
    · rw [hE, wD_image q D _ hinj]; unfold wD
      refine Finset.prod_congr rfl (fun A hA => ?_)
      rw [fP_eq_self β A (hc' A hA)]
    · have : cuts (Xp X β) D = insert (β + 1) ((cuts X E).erase β) := by
        ext w
        rw [Finset.mem_insert, Finset.mem_erase]
        by_cases h2 : w = β
        · subst h2; simp only [hcutb', false_iff, not_or]
          exact ⟨fun h => hb1 h.symm, fun h => h.1 rfl⟩
        · by_cases h3 : w = β + 1
          · subst h3; simp only [true_or, iff_true]; exact hcutb1'.2 hc'
          · rw [← hcutw w h2 h3]; simp [h2, h3]
      rw [this, Finset.prod_insert]
      simp only [Finset.mem_erase, not_and]; intro _ h; exact hcutb1 h
  · intro hc
    have hc' : ¬ ∀ A ∈ D, ¬ IsEp A (β + 1) := fun h => hc (hcutβ.2 h)
    push_neg at hc'
    obtain ⟨A₀, hA₀, hep⟩ := hc'
    constructor
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext w
      by_cases h2 : w = β
      · subst h2; simp only [hcutb', hc]
      · by_cases h3 : w = β + 1
        · subst h3
          simp only [hcutb1, iff_false]; intro h; exact (hcutb1'.1 h) A₀ hA₀ hep
        · rw [hcutw w h2 h3]
    · have hothers : ∀ A ∈ D.erase A₀, fP β A = A := by
        intro A hA
        rw [Finset.mem_erase] at hA
        exact fP_eq_self β A (fun h => hD.sep A₀ hA₀ A hA.2 (Ne.symm hA.1) _ hep h)
      have hwE : wD q E = ((q : ℝ) ^ (fP β A₀).card)⁻¹ * ∏ A ∈ D.erase A₀, ((q : ℝ) ^ A.card)⁻¹ := by
        rw [hE, wD_image q D _ hinj, ← Finset.mul_prod_erase D _ hA₀]
        congr 1
        exact Finset.prod_congr rfl (fun A hA => by rw [hothers A hA])
      have hwD : wD q D = ((q : ℝ) ^ A₀.card)⁻¹ * ∏ A ∈ D.erase A₀, ((q : ℝ) ^ A.card)⁻¹ := by
        unfold wD; rw [← Finset.mul_prod_erase D _ hA₀]
      have hst : (∃ B ∈ E, IsStart B β) ↔ IsStart A₀ (β + 1) := by
        constructor
        · rintro ⟨B, hB, hBs⟩
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
          rw [fP_start β hn A (hF1 A hA), if_pos rfl] at hBs
          by_contra hne
          have : A ≠ A₀ := fun h => hne (h ▸ hBs)
          exact hD.sep A hA A₀ hA₀ this _ (Or.inl hBs) hep
        · intro hs
          exact ⟨fP β A₀, Finset.mem_image_of_mem _ hA₀,
            (fP_start β hn A₀ (hF1 A₀ hA₀) β).2 (by rw [if_pos rfl]; exact hs)⟩
      have hqne : (q : ℝ) ≠ 0 := by positivity
      by_cases hs : IsStart A₀ (β + 1)
      · rw [if_pos (hst.2 hs), hwE, hwD, card_fP_start β A₀ hs, pow_succ]
        field_simp
      · rw [if_neg (fun h => hs (hst.1 h)), hwE, hwD]
        have he : IsEnd A₀ (β + 1) := by
          rcases hep with h | h
          · exact absurd h hs
          · exact h
        rw [← card_fP_end β A₀ he hs, pow_succ]
        field_simp

open Classical in
theorem relM1 (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h1 : ¬ IsWall X (β - 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xm X β) D) (h : Fin n → ℝ) :
    (β ∈ cuts X (D.image (fM β)) → wD q D = wD q (D.image (fM β)) ∧
      ∏ w ∈ cuts (Xm X β) D, h w = h (β - 1) * ∏ w ∈ (cuts X (D.image (fM β))).erase β, h w) ∧
    (β ∉ cuts X (D.image (fM β)) → ∏ w ∈ cuts (Xm X β) D, h w = ∏ w ∈ cuts X (D.image (fM β)), h w ∧
      wD q D = if (∃ A ∈ D.image (fM β), IsStart A β) then wD q (D.image (fM β)) / q
        else q * wD q (D.image (fM β))) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD.wall A hA β h)
  have hW1 : IsWall (Xm X β) (β - 1) := (wall_Xm_pred X β hn hβ).2 h1
  have hinj : Set.InjOn (fM β) D := fun A hA A' hA' he => by
    rw [← gM_fM β hn A (hF1 A hA), ← gM_fM β hn A' (hF1 A' hA'), he]
  set E := D.image (fM β) with hE
  have hepE : ∀ w, (∀ B ∈ E, ¬ IsEp B w) ↔ (if w = β then ∀ A ∈ D, ¬ IsEp A (β - 1)
      else if w = β - 1 then True else ∀ A ∈ D, ¬ IsEp A w) := by
    intro w
    simp only [hE, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    split_ifs with h2 h3
    · subst h2
      constructor
      · intro H A hA hA'; exact H A hA ((fM_ep w hn A (hF1 A hA) w).2 (by rw [if_pos rfl]; exact hA'))
      · intro H A hA hA'; rw [fM_ep w hn A (hF1 A hA) w, if_pos rfl] at hA'; exact H A hA hA'
    · subst h3
      simp only [iff_true]
      intro A hA hA'
      rw [fM_ep β hn A (hF1 A hA), if_neg h2, if_pos rfl] at hA'; exact hA'
    · constructor
      · intro H A hA hA'
        exact H A hA ((fM_ep β hn A (hF1 A hA) w).2 (by rw [if_neg h2, if_neg h3]; exact hA'))
      · intro H A hA hA'; rw [fM_ep β hn A (hF1 A hA), if_neg h2, if_neg h3] at hA'; exact H A hA hA'
  have hcutβ : β ∈ cuts X E ↔ ∀ A ∈ D, ¬ IsEp A (β - 1) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hepE β, if_pos rfl]; exact ⟨fun h => h.2, fun h => ⟨hβ, h⟩⟩
  have hcutw : ∀ w, w ≠ β → w ≠ β - 1 → (w ∈ cuts X E ↔ w ∈ cuts (Xm X β) D) := by
    intro w h2 h3
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hepE w, if_neg h2, if_neg h3, wall_Xm_other X β w h2 h3]
  have hcutb1 : β - 1 ∉ cuts X E := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro h; exact absurd h h1
  have hcutb' : β ∉ cuts (Xm X β) D := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro h; exact absurd h (wall_Xm_beta X β hn)
  have hcutb1' : β - 1 ∈ cuts (Xm X β) D ↔ ∀ A ∈ D, ¬ IsEp A (β - 1) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hW1, h⟩⟩
  have hb1 : β - 1 ≠ β := sub_one_ne hn β
  constructor
  · intro hc
    have hc' := hcutβ.1 hc
    constructor
    · rw [hE, wD_image q D _ hinj]; unfold wD
      refine Finset.prod_congr rfl (fun A hA => ?_)
      rw [fM_eq_self β A (hc' A hA)]
    · have : cuts (Xm X β) D = insert (β - 1) ((cuts X E).erase β) := by
        ext w
        rw [Finset.mem_insert, Finset.mem_erase]
        by_cases h2 : w = β
        · subst h2; simp only [hcutb', false_iff, not_or]
          exact ⟨fun h => hb1 h.symm, fun h => h.1 rfl⟩
        · by_cases h3 : w = β - 1
          · subst h3; simp only [true_or, iff_true]; exact hcutb1'.2 hc'
          · rw [← hcutw w h2 h3]; simp [h2, h3]
      rw [this, Finset.prod_insert]
      simp only [Finset.mem_erase, not_and]; intro _ h; exact hcutb1 h
  · intro hc
    have hc' : ¬ ∀ A ∈ D, ¬ IsEp A (β - 1) := fun h => hc (hcutβ.2 h)
    push_neg at hc'
    obtain ⟨A₀, hA₀, hep⟩ := hc'
    constructor
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext w
      by_cases h2 : w = β
      · subst h2; simp only [hcutb', hc]
      · by_cases h3 : w = β - 1
        · subst h3
          simp only [hcutb1, iff_false]; intro h; exact (hcutb1'.1 h) A₀ hA₀ hep
        · rw [hcutw w h2 h3]
    · have hothers : ∀ A ∈ D.erase A₀, fM β A = A := by
        intro A hA
        rw [Finset.mem_erase] at hA
        exact fM_eq_self β A (fun h => hD.sep A₀ hA₀ A hA.2 (Ne.symm hA.1) _ hep h)
      have hwE : wD q E = ((q : ℝ) ^ (fM β A₀).card)⁻¹ * ∏ A ∈ D.erase A₀, ((q : ℝ) ^ A.card)⁻¹ := by
        rw [hE, wD_image q D _ hinj, ← Finset.mul_prod_erase D _ hA₀]
        congr 1
        exact Finset.prod_congr rfl (fun A hA => by rw [hothers A hA])
      have hwD : wD q D = ((q : ℝ) ^ A₀.card)⁻¹ * ∏ A ∈ D.erase A₀, ((q : ℝ) ^ A.card)⁻¹ := by
        unfold wD; rw [← Finset.mul_prod_erase D _ hA₀]
      have hst : (∃ B ∈ E, IsStart B β) ↔ IsStart A₀ (β - 1) := by
        constructor
        · rintro ⟨B, hB, hBs⟩
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
          rw [fM_start β hn A (hF1 A hA), if_pos rfl] at hBs
          by_contra hne
          have : A ≠ A₀ := fun h => hne (h ▸ hBs)
          exact hD.sep A hA A₀ hA₀ this _ (Or.inl hBs) hep
        · intro hs
          exact ⟨fM β A₀, Finset.mem_image_of_mem _ hA₀,
            (fM_start β hn A₀ (hF1 A₀ hA₀) β).2 (by rw [if_pos rfl]; exact hs)⟩
      have hqne : (q : ℝ) ≠ 0 := by positivity
      by_cases hs : IsStart A₀ (β - 1)
      · rw [if_pos (hst.2 hs), hwE, hwD]
        have hne : ¬ IsEnd A₀ (β - 1) := fun he => he.2 hs.1
        rw [← card_fM_start' β A₀ hs hne, pow_succ]
        field_simp
      · rw [if_neg (fun h => hs (hst.1 h)), hwE, hwD]
        have he : IsEnd A₀ (β - 1) := by
          rcases hep with h | h
          · exact absurd h hs
          · exact h
        rw [card_fM_end' β A₀ he, pow_succ]
        field_simp

open Classical in
theorem relP2 (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h1 : IsWall X (β + 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xp X β) D) (h : Fin n → ℝ) :
    (β ∈ cuts X (insert {β} D) → wD q D = wD q (insert {β} D) ∧
      ∏ w ∈ cuts (Xp X β) D, h w = h (β + 1) * ∏ w ∈ (cuts X (insert {β} D)).erase β, h w) ∧
    (β ∉ cuts X (insert {β} D) → ∏ w ∈ cuts (Xp X β) D, h w = ∏ w ∈ cuts X (insert {β} D), h w ∧
      wD q D = if (∃ A ∈ insert {β} D, IsStart A β) then q * wD q (insert {β} D)
        else wD q (insert {β} D) / q) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD.wall A hA β h)
  have hW1 : ¬ IsWall (Xp X β) (β + 1) := fun h => (wall_Xp_succ X β hn hβ).1 h h1
  have hnot : {β} ∉ D := fun h => hF1 _ h ((ep_single hn β β).2 (Or.inl rfl))
  have hβc : β ∉ cuts X (insert {β} D) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall]
    intro _; exact ⟨{β}, Finset.mem_insert_self _ _, fun h => h ((ep_single hn β β).2 (Or.inl rfl))⟩
  refine ⟨fun h => absurd h hβc, fun _ => ⟨?_, ?_⟩⟩
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
    by_cases h2 : w = β
    · subst h2
      constructor
      · intro h; exact absurd h.1 (wall_Xp_beta X w hn)
      · intro h; exact absurd ((ep_single hn w w).2 (Or.inl rfl)) h.2.1
    · by_cases h3 : w = β + 1
      · subst h3
        constructor
        · intro h; exact absurd h.1 hW1
        · intro h; exact absurd ((ep_single hn β _).2 (Or.inr rfl)) h.2.1
      · rw [wall_Xp_other X β w h2 h3]
        have : ¬ IsEp {β} w := fun h => by
          rcases (ep_single hn β w).1 h with h | h
          · exact h2 h
          · exact h3 h
        tauto
  · rw [if_pos ⟨{β}, Finset.mem_insert_self _ _, (start_single hn β β).2 rfl⟩]
    unfold wD
    rw [Finset.prod_insert hnot, Finset.card_singleton, pow_one]
    have hqne : (q : ℝ) ≠ 0 := by positivity
    field_simp

open Classical in
theorem relM2 (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h1 : IsWall X (β - 1))
    (D : Finset (Finset (Fin n))) (hD : IsRD (Xm X β) D) (h : Fin n → ℝ) :
    (β ∈ cuts X (insert {β - 1} D) → wD q D = wD q (insert {β - 1} D) ∧
      ∏ w ∈ cuts (Xm X β) D, h w = h (β - 1) * ∏ w ∈ (cuts X (insert {β - 1} D)).erase β, h w) ∧
    (β ∉ cuts X (insert {β - 1} D) → ∏ w ∈ cuts (Xm X β) D, h w = ∏ w ∈ cuts X (insert {β - 1} D), h w ∧
      wD q D = if (∃ A ∈ insert {β - 1} D, IsStart A β) then wD q (insert {β - 1} D) / q
        else q * wD q (insert {β - 1} D)) := by
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD.wall A hA β h)
  have hW1 : ¬ IsWall (Xm X β) (β - 1) := fun h => (wall_Xm_pred X β hn hβ).1 h h1
  have hb1 : β - 1 + 1 = β := sub_add_cancel β 1
  have hepb : IsEp {β - 1} β := (ep_single hn (β - 1) β).2 (Or.inr hb1.symm)
  have hnot : {β - 1} ∉ D := fun h => hF1 _ h hepb
  have hβc : β ∉ cuts X (insert {β - 1} D) := by
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall]
    intro _; exact ⟨{β - 1}, Finset.mem_insert_self _ _, fun h => h hepb⟩
  refine ⟨fun h => absurd h hβc, fun _ => ⟨?_, ?_⟩⟩
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w
    unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
    by_cases h2 : w = β
    · subst h2
      constructor
      · intro h; exact absurd h.1 (wall_Xm_beta X w hn)
      · intro h; exact absurd hepb h.2.1
    · by_cases h3 : w = β - 1
      · subst h3
        constructor
        · intro h; exact absurd h.1 hW1
        · intro h; exact absurd ((ep_single hn _ _).2 (Or.inl rfl)) h.2.1
      · rw [wall_Xm_other X β w h2 h3]
        have : ¬ IsEp {β - 1} w := fun h => by
          rcases (ep_single hn (β - 1) w).1 h with h | h
          · exact h3 h
          · rw [hb1] at h; exact h2 h
        tauto
  · have hns : ¬ ∃ A ∈ insert {β - 1} D, IsStart A β := by
      rintro ⟨A, hA, hs⟩
      rcases Finset.mem_insert.1 hA with rfl | hA
      · have := (start_single hn (β - 1) β).1 hs; exact sub_one_ne hn β this.symm
      · exact hF1 A hA (Or.inl hs)
    rw [if_neg hns]
    unfold wD
    rw [Finset.prod_insert hnot, Finset.card_singleton, pow_one]
    have hqne : (q : ℝ) ≠ 0 := by positivity
    field_simp

end Wt

/-! ## the single-gate super-harmonic inequality -/

def ppB (q : ℕ) : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1)

section Gate
variable (X : Finset (Fin n)) (β : Fin n)

open Classical in
def PhiP (D : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  if IsWall X (β + 1) then insert {β} D else D.image (fP β)

open Classical in
def PhiM (D : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  if IsWall X (β - 1) then insert {β - 1} D else D.image (fM β)

lemma rds_mem {Y : Finset (Fin n)} {D : Finset (Finset (Fin n))} : D ∈ RDs Y ↔ IsRD Y D := by
  unfold RDs; simp

lemma PhiP_mem (hn : 2 ≤ n) (hβ : IsWall X β) (D : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xp X β)) :
    PhiP X β D ∈ RDs X := by
  rw [rds_mem] at hD ⊢
  unfold PhiP; split_ifs with h1
  · exact pullP2_valid X β hn hβ h1 D hD
  · exact pullP_valid X β hn hβ h1 D hD

lemma PhiM_mem (hn : 2 ≤ n) (hβ : IsWall X β) (D : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xm X β)) :
    PhiM X β D ∈ RDs X := by
  rw [rds_mem] at hD ⊢
  unfold PhiM; split_ifs with h1
  · exact pullM2_valid X β hn hβ h1 D hD
  · exact pullM_valid X β hn hβ h1 D hD

lemma PhiP_inj (hn : 2 ≤ n) (D D' : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xp X β))
    (hD' : D' ∈ RDs (Xp X β)) (he : PhiP X β D = PhiP X β D') : D = D' := by
  rw [rds_mem] at hD hD'
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD.wall A hA β h)
  have hF1' : ∀ A ∈ D', ¬ IsEp A β := fun A hA h => wall_Xp_beta X β hn (hD'.wall A hA β h)
  unfold PhiP at he; split_ifs at he with h1
  · have hn1 : {β} ∉ D := fun h => hF1 _ h ((ep_single hn β β).2 (Or.inl rfl))
    have hn2 : {β} ∉ D' := fun h => hF1' _ h ((ep_single hn β β).2 (Or.inl rfl))
    rw [← Finset.erase_insert hn1, he, Finset.erase_insert hn2]
  · have k1 : (D.image (fP β)).image (gP β) = D := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := D)]
      exact Finset.image_congr (fun A hA => gP_fP β hn A (hF1 A hA))
    have k2 : (D'.image (fP β)).image (gP β) = D' := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := D')]
      exact Finset.image_congr (fun A hA => gP_fP β hn A (hF1' A hA))
    rw [← k1, he, k2]

lemma PhiM_inj (hn : 2 ≤ n) (D D' : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xm X β))
    (hD' : D' ∈ RDs (Xm X β)) (he : PhiM X β D = PhiM X β D') : D = D' := by
  rw [rds_mem] at hD hD'
  have hF1 : ∀ A ∈ D, ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD.wall A hA β h)
  have hF1' : ∀ A ∈ D', ¬ IsEp A β := fun A hA h => wall_Xm_beta X β hn (hD'.wall A hA β h)
  have hb1 : β - 1 + 1 = β := sub_add_cancel β 1
  unfold PhiM at he; split_ifs at he with h1
  · have hn1 : {β - 1} ∉ D := fun h => hF1 _ h ((ep_single hn _ β).2 (Or.inr hb1.symm))
    have hn2 : {β - 1} ∉ D' := fun h => hF1' _ h ((ep_single hn _ β).2 (Or.inr hb1.symm))
    rw [← Finset.erase_insert hn1, he, Finset.erase_insert hn2]
  · have k1 : (D.image (fM β)).image (gM β) = D := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := D)]
      exact Finset.image_congr (fun A hA => gM_fM β hn A (hF1 A hA))
    have k2 : (D'.image (fM β)).image (gM β) = D' := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := D')]
      exact Finset.image_congr (fun A hA => gM_fM β hn A (hF1' A hA))
    rw [← k1, he, k2]

open Classical in
def alphaP (q : ℕ) (h : Fin n → ℝ) (D : Finset (Finset (Fin n))) : ℝ :=
  ppB q * (if β ∈ cuts X D then wD q D * h (β + 1) * ∏ w ∈ (cuts X D).erase β, h w
    else (if (∃ A ∈ D, IsStart A β) then q * wD q D else wD q D / q) * ∏ w ∈ cuts X D, h w)

open Classical in
def alphaM (q : ℕ) (h : Fin n → ℝ) (D : Finset (Finset (Fin n))) : ℝ :=
  ppB q * (if β ∈ cuts X D then wD q D * h (β - 1) * ∏ w ∈ (cuts X D).erase β, h w
    else (if (∃ A ∈ D, IsStart A β) then wD q D / q else q * wD q D) * ∏ w ∈ cuts X D, h w)

lemma wD_nonneg (q : ℕ) (D : Finset (Finset (Fin n))) : 0 ≤ wD q D := by
  unfold wD; exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma termP (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h : Fin n → ℝ)
    (D : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xp X β)) :
    ppB q * (wD q D * ∏ w ∈ cuts (Xp X β) D, h w) = alphaP X β q h (PhiP X β D) := by
  rw [rds_mem] at hD
  by_cases h1 : IsWall X (β + 1)
  · have hPhi : PhiP X β D = insert {β} D := by unfold PhiP; rw [if_pos h1]
    rw [hPhi]
    obtain ⟨r1, r2⟩ := relP2 X β hn q hq hβ h1 D hD h
    unfold alphaP
    by_cases hc : β ∈ cuts X (insert {β} D)
    · obtain ⟨e1, e2⟩ := r1 hc; rw [if_pos hc, e1, e2]; ring
    · obtain ⟨e1, e2⟩ := r2 hc; rw [if_neg hc, e1, e2]
  · have hPhi : PhiP X β D = D.image (fP β) := by unfold PhiP; rw [if_neg h1]
    rw [hPhi]
    obtain ⟨r1, r2⟩ := relP1 X β hn q hq hβ h1 D hD h
    unfold alphaP
    by_cases hc : β ∈ cuts X (D.image (fP β))
    · obtain ⟨e1, e2⟩ := r1 hc; rw [if_pos hc, e1, e2]; ring
    · obtain ⟨e1, e2⟩ := r2 hc; rw [if_neg hc, e1, e2]

lemma termM (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (hβ : IsWall X β) (h : Fin n → ℝ)
    (D : Finset (Finset (Fin n))) (hD : D ∈ RDs (Xm X β)) :
    ppB q * (wD q D * ∏ w ∈ cuts (Xm X β) D, h w) = alphaM X β q h (PhiM X β D) := by
  rw [rds_mem] at hD
  by_cases h1 : IsWall X (β - 1)
  · have hPhi : PhiM X β D = insert {β - 1} D := by unfold PhiM; rw [if_pos h1]
    rw [hPhi]
    obtain ⟨r1, r2⟩ := relM2 X β hn q hq hβ h1 D hD h
    unfold alphaM
    by_cases hc : β ∈ cuts X (insert {β - 1} D)
    · obtain ⟨e1, e2⟩ := r1 hc; rw [if_pos hc, e1, e2]; ring
    · obtain ⟨e1, e2⟩ := r2 hc; rw [if_neg hc, e1, e2]
  · have hPhi : PhiM X β D = D.image (fM β) := by unfold PhiM; rw [if_neg h1]
    rw [hPhi]
    obtain ⟨r1, r2⟩ := relM1 X β hn q hq hβ h1 D hD h
    unfold alphaM
    by_cases hc : β ∈ cuts X (D.image (fM β))
    · obtain ⟨e1, e2⟩ := r1 hc; rw [if_pos hc, e1, e2]; ring
    · obtain ⟨e1, e2⟩ := r2 hc; rw [if_neg hc, e1, e2]

lemma alphaP_nonneg (q : ℕ) (hq : 0 < q) (h : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x)
    (D : Finset (Finset (Fin n))) : 0 ≤ alphaP X β q h D := by
  have hw := wD_nonneg q D
  unfold alphaP ppB
  apply mul_nonneg (by positivity)
  split_ifs
  · exact mul_nonneg (mul_nonneg hw (hh _)) (Finset.prod_nonneg (fun _ _ => hh _))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => hh _))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => hh _))

lemma alphaM_nonneg (q : ℕ) (hq : 0 < q) (h : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x)
    (D : Finset (Finset (Fin n))) : 0 ≤ alphaM X β q h D := by
  have hw := wD_nonneg q D
  unfold alphaM ppB
  apply mul_nonneg (by positivity)
  split_ifs
  · exact mul_nonneg (mul_nonneg hw (hh _)) (Finset.prod_nonneg (fun _ _ => hh _))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => hh _))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => hh _))

lemma alpha_pt (q : ℕ) (hq : 0 < q) (h h' : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hh' : ∀ x, x ≠ β → h' x = h x) (hβ' : ppB q * h (β + 1) + ppB q * h (β - 1) ≤ h' β)
    (D : Finset (Finset (Fin n))) :
    alphaP X β q h D + alphaM X β q h D ≤ wD q D * ∏ w ∈ cuts X D, h' w := by
  have hw := wD_nonneg q D
  have hq' : (q : ℝ) ≠ 0 := by positivity
  unfold alphaP alphaM
  by_cases hc : β ∈ cuts X D
  · rw [if_pos hc, if_pos hc, ← Finset.mul_prod_erase _ _ hc]
    have : ∏ w ∈ (cuts X D).erase β, h' w = ∏ w ∈ (cuts X D).erase β, h w :=
      Finset.prod_congr rfl (fun w hw => hh' w (Finset.ne_of_mem_erase hw))
    rw [this]
    have hP : 0 ≤ ∏ w ∈ (cuts X D).erase β, h w := Finset.prod_nonneg (fun _ _ => hh _)
    have := mul_le_mul_of_nonneg_left hβ' (mul_nonneg hw hP)
    nlinarith
  · rw [if_neg hc, if_neg hc]
    have : ∏ w ∈ cuts X D, h' w = ∏ w ∈ cuts X D, h w :=
      Finset.prod_congr rfl (fun w hw => hh' w (fun e => hc (e ▸ hw)))
    rw [this]
    have key : ppB q * (q * wD q D) + ppB q * (wD q D / q) = wD q D := by
      unfold ppB; field_simp
    split_ifs
    · apply le_of_eq
      calc _ = (ppB q * (q * wD q D) + ppB q * (wD q D / q)) * ∏ w ∈ cuts X D, h w := by ring
        _ = _ := by rw [key]
    · apply le_of_eq
      calc _ = (ppB q * (q * wD q D) + ppB q * (wD q D / q)) * ∏ w ∈ cuts X D, h w := by ring
        _ = _ := by rw [key]

theorem gate_super (hn : 2 ≤ n) (q : ℕ) (hq : 0 < q) (h h' : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x)
    (hh' : ∀ x, x ≠ β → h' x = h x) (hβ' : ppB q * h (β + 1) + ppB q * h (β - 1) ≤ h' β)
    (hβ : IsWall X β) :
    ppB q * Psi q h (Xp X β) + ppB q * Psi q h (Xm X β) ≤ Psi q h' X := by
  have e1 : ppB q * Psi q h (Xp X β) = ∑ D ∈ (RDs (Xp X β)).image (PhiP X β), alphaP X β q h D := by
    unfold Psi
    rw [Finset.mul_sum, Finset.sum_image (fun D hD D' hD' he => PhiP_inj X β hn D D' hD hD' he)]
    exact Finset.sum_congr rfl (fun D hD => termP X β hn q hq hβ h D hD)
  have e2 : ppB q * Psi q h (Xm X β) = ∑ D ∈ (RDs (Xm X β)).image (PhiM X β), alphaM X β q h D := by
    unfold Psi
    rw [Finset.mul_sum, Finset.sum_image (fun D hD D' hD' he => PhiM_inj X β hn D D' hD hD' he)]
    exact Finset.sum_congr rfl (fun D hD => termM X β hn q hq hβ h D hD)
  have s1 : (RDs (Xp X β)).image (PhiP X β) ⊆ RDs X := by
    intro D hD; obtain ⟨D', hD', rfl⟩ := Finset.mem_image.1 hD; exact PhiP_mem X β hn hβ D' hD'
  have s2 : (RDs (Xm X β)).image (PhiM X β) ⊆ RDs X := by
    intro D hD; obtain ⟨D', hD', rfl⟩ := Finset.mem_image.1 hD; exact PhiM_mem X β hn hβ D' hD'
  rw [e1, e2]
  calc _ ≤ ∑ D ∈ RDs X, alphaP X β q h D + ∑ D ∈ RDs X, alphaM X β q h D :=
        add_le_add (Finset.sum_le_sum_of_subset_of_nonneg s1
          (fun D _ _ => alphaP_nonneg X β q hq h hh D))
          (Finset.sum_le_sum_of_subset_of_nonneg s2 (fun D _ _ => alphaM_nonneg X β q hq h hh D))
    _ = ∑ D ∈ RDs X, (alphaP X β q h D + alphaM X β q h D) := by rw [Finset.sum_add_distrib]
    _ ≤ ∑ D ∈ RDs X, wD q D * ∏ w ∈ cuts X D, h' w :=
        Finset.sum_le_sum (fun D _ => alpha_pt X β q hq h h' hh hh' hβ' D)
    _ = Psi q h' X := rfl

end Gate

/-! ## a set with a unique start is a cyclic interval -/

section Cyc

open scoped Fin.NatCast

lemma natCast_add_sub (s : Fin n) (j : ℕ) : s + ((j + 1 : ℕ) : Fin n) - 1 = s + (j : Fin n) := by
  rw [Nat.cast_add, Nat.cast_one]; abel

lemma natCast_pred (hn : 2 ≤ n) (s : Fin n) : s + ((n - 1 : ℕ) : Fin n) = s - 1 := by
  have h0 : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by
    rw [← Nat.cast_one (R := Fin n), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Fin.natCast_self]
  rw [eq_neg_of_add_eq_zero_left h0, sub_eq_add_neg]

theorem cyc_interval (hn : 2 ≤ n) (A : Finset (Fin n)) (s : Fin n) (hs : IsStart A s)
    (hu : ∀ w, IsStart A w → w = s) :
    ∃ L : ℕ, 1 ≤ L ∧ L < n ∧ ∀ j : ℕ, j < n → (s + (j : Fin n) ∈ A ↔ j < L) := by
  have hex : ∃ j : ℕ, 1 ≤ j ∧ s + (j : Fin n) ∉ A := by
    refine ⟨n - 1, by omega, ?_⟩
    rw [natCast_pred hn]; exact hs.2
  classical
  let L := Nat.find hex
  have hL1 : 1 ≤ L := (Nat.find_spec hex).1
  have hLA : s + (L : Fin n) ∉ A := (Nat.find_spec hex).2
  have hLmin : ∀ j, 1 ≤ j → j < L → s + (j : Fin n) ∈ A := by
    intro j h1 h2
    by_contra hc
    exact Nat.find_min hex h2 ⟨h1, hc⟩
  have hLn : L < n := by
    have := Nat.find_min' hex (show 1 ≤ n - 1 ∧ s + ((n - 1 : ℕ) : Fin n) ∉ A from by
      refine ⟨by omega, ?_⟩
      rw [natCast_pred hn]; exact hs.2)
    omega
  refine ⟨L, hL1, hLn, ?_⟩
  intro j hj
  constructor
  · intro hmem
    by_contra hge
    push_neg at hge
    -- smallest j' ≥ L with s + j' ∈ A
    have hex2 : ∃ j', L ≤ j' ∧ j' < n ∧ s + (j' : Fin n) ∈ A := ⟨j, hge, hj, hmem⟩
    let j' := Nat.find hex2
    have hj'1 : L ≤ j' := (Nat.find_spec hex2).1
    have hj'2 : j' < n := (Nat.find_spec hex2).2.1
    have hj'3 : s + (j' : Fin n) ∈ A := (Nat.find_spec hex2).2.2
    have hj'L : j' ≠ L := fun h => hLA (h ▸ hj'3)
    have hprev : s + ((j' - 1 : ℕ) : Fin n) ∉ A := by
      intro hc
      exact Nat.find_min hex2 (show j' - 1 < j' by omega) ⟨by omega, by omega, hc⟩
    have hst : IsStart A (s + (j' : Fin n)) := by
      refine ⟨hj'3, ?_⟩
      have : s + (j' : Fin n) - 1 = s + ((j' - 1 : ℕ) : Fin n) := by
        obtain ⟨k, hk⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
        rw [hk, natCast_add_sub]; simp
      rw [this]; exact hprev
    have heq := hu _ hst
    have : ((j' : Fin n) : Fin n) = 0 := by
      have := congrArg (fun x => x - s) heq; simpa using this
    have hv := congrArg Fin.val this
    rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hj'2] at hv
    omega
  · intro hjL
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simpa using hs.1
    · exact hLmin j hpos hjL

end Cyc

/-! ## the alternating subsystem: intervals, walls -/

section Alt
open DisjointSubsys
open scoped Fin.NatCast
variable {m : ℕ} (ℓ : Fin (2 * m) → ℕ)

def Sx (k : ℕ) : ℕ := ∑ j : Fin (2 * m), if j.val < k then ℓ j else 0

lemma intervalStart_eq (k : Fin (2 * m)) : intervalStart ℓ k = Sx ℓ k.val := by
  unfold intervalStart Sx
  exact Finset.sum_congr rfl (fun j _ => by simp only [Fin.lt_def])

lemma Sx_zero : Sx ℓ 0 = 0 := by simp [Sx]

lemma Sx_succ (k : ℕ) (hk : k < 2 * m) : Sx ℓ (k + 1) = Sx ℓ k + ℓ ⟨k, hk⟩ := by
  unfold Sx
  have : ∀ j : Fin (2 * m), (if j.val < k + 1 then ℓ j else 0) =
      (if j.val < k then ℓ j else 0) + (if j = ⟨k, hk⟩ then ℓ j else 0) := by
    intro j
    by_cases h1 : j.val < k
    · have : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, this, show j.val < k + 1 by omega]
    · by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp
      · have : ¬ j.val < k + 1 := fun h => h2 (Fin.ext (by simp; omega))
        simp [h1, h2, this]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma Sx_top : Sx ℓ (2 * m) = ∑ k, ℓ k := by
  unfold Sx; exact Finset.sum_congr rfl (fun j _ => by simp [j.isLt])

lemma Sx_mono {k k' : ℕ} (h : k ≤ k') : Sx ℓ k ≤ Sx ℓ k' := by
  unfold Sx
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> omega

lemma Sx_lt (k k' : ℕ) (hk : k < k') (hk2 : k < 2 * m) : Sx ℓ k + ℓ ⟨k, hk2⟩ ≤ Sx ℓ k' := by
  rw [← Sx_succ]; exact Sx_mono ℓ hk

lemma interval_uniq (k k' : Fin (2 * m)) (v : ℕ) (h1 : Sx ℓ k ≤ v) (h2 : v < Sx ℓ k + ℓ k)
    (h1' : Sx ℓ k' ≤ v) (h2' : v < Sx ℓ k' + ℓ k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := Sx_lt ℓ k k' h k.isLt; simp only [Fin.eta] at this; omega
  · have := Sx_lt ℓ k' k h k'.isLt; simp only [Fin.eta] at this; omega

lemma interval_exists (v : ℕ) (hv : v < Sx ℓ (2 * m)) :
    ∃ k : Fin (2 * m), Sx ℓ k ≤ v ∧ v < Sx ℓ k + ℓ k := by
  -- largest k with Sx k ≤ v
  classical
  have hex : ∃ k, k ≤ 2 * m ∧ v < Sx ℓ k := ⟨2 * m, le_rfl, hv⟩
  let k₁ := Nat.find hex
  have hk1 : k₁ ≤ 2 * m ∧ v < Sx ℓ k₁ := Nat.find_spec hex
  have hk0 : k₁ ≠ 0 := fun h => by rw [h, Sx_zero] at hk1; omega
  obtain ⟨k, hk⟩ : ∃ k, k₁ = k + 1 := ⟨k₁ - 1, by omega⟩
  have hk2 : k < 2 * m := by omega
  have hle : Sx ℓ k ≤ v := by
    by_contra hc
    exact Nat.find_min hex (show k < k₁ by omega) ⟨by omega, by omega⟩
  refine ⟨⟨k, hk2⟩, hle, ?_⟩
  have := hk1.2; rw [hk, Sx_succ ℓ k hk2] at this; exact this

lemma mod_two (a : ℕ) (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

def off (r x : Fin n) : ℕ := (x.val + n - r.val) % n

lemma off_lt (r x : Fin n) : off r x < n := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))

lemma off_add (r : Fin n) (v : ℕ) (hv : v < n) : off r (r + (v : Fin n)) = v := by
  unfold off
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hv]
  have hr := r.isLt
  rw [mod_two (r.val + v) (by omega)]
  split_ifs with h
  · rw [mod_two _ (by omega)]; split_ifs <;> omega
  · rw [mod_two _ (by omega)]; split_ifs <;> omega

lemma natCast_mod' (c : ℕ) : ((c % n : ℕ) : Fin n) = (c : Fin n) := by
  apply Fin.ext; rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_mod]

lemma off_add' (r : Fin n) (c : ℕ) : off r (r + (c : Fin n)) = c % n := by
  rw [← natCast_mod']; exact off_add r _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n)))

lemma eq_add_off (r x : Fin n) : x = r + ((off r x : ℕ) : Fin n) := by
  apply Fin.ext
  have hr := r.isLt; have hx := x.isLt
  unfold off
  rw [Fin.val_add, Fin.val_natCast, Nat.mod_mod]
  rw [mod_two (x.val + n - r.val) (by omega)]
  split_ifs with h
  · rw [mod_two _ (by omega)]; split_ifs <;> omega
  · rw [mod_two _ (by omega)]; split_ifs <;> omega

lemma off_sub_one (hn : 2 ≤ n) (r x : Fin n) : off r (x - 1) = (off r x + n - 1) % n := by
  have hx := eq_add_off r x
  have hlt := off_lt r x
  set o := off r x
  have : x - 1 = r + ((o + n - 1 : ℕ) : Fin n) := by
    rw [hx]
    have : ((o + n - 1 : ℕ) : Fin n) = (o : Fin n) - 1 := by
      rw [show o + n - 1 = o + (n - 1) by omega, Nat.cast_add]
      have h0 : ((n - 1 : ℕ) : Fin n) + 1 = 0 := by
        rw [← Nat.cast_one (R := Fin n), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Fin.natCast_self]
      rw [eq_neg_of_add_eq_zero_left h0, sub_eq_add_neg]
    rw [this]
    have : off r (r + ((off r x : ℕ) : Fin n)) = off r x := off_add r _ (off_lt r x)
    abel
  rw [this]
  exact off_add' r _

lemma Sx_lt_n (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (k : Fin (2 * m)) : Sx ℓ k < n := by
  have := Sx_lt ℓ k (2 * m) k.isLt k.isLt
  rw [Sx_top, hsum] at this; simp only [Fin.eta] at this; have := hℓ k; omega

lemma mem_XA (r x : Fin n) : x ∈ altSubsystem ℓ r ↔
    ∃ k : Fin (2 * m), k.val % 2 = 0 ∧ Sx ℓ k ≤ off r x ∧ off r x < Sx ℓ k + ℓ k := by
  unfold altSubsystem off
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, intervalStart_eq]

lemma mem_XA_of (r x : Fin n) (k : Fin (2 * m)) (h1 : Sx ℓ k ≤ off r x) (h2 : off r x < Sx ℓ k + ℓ k) :
    x ∈ altSubsystem ℓ r ↔ k.val % 2 = 0 := by
  rw [mem_XA]
  constructor
  · rintro ⟨k', hk', h1', h2'⟩
    rw [interval_uniq ℓ k k' _ h1 h2 h1' h2']; exact hk'
  · intro hk; exact ⟨k, hk, h1, h2⟩

lemma wall_XA (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r w : Fin n) :
    IsWall (altSubsystem ℓ r) w ↔ ∃ k : Fin (2 * m), off r w = Sx ℓ k := by
  have hv := off_lt r w
  have hu := off_sub_one hn r w
  set v := off r w with hvdef
  have htop : Sx ℓ (2 * m) = n := by rw [Sx_top, hsum]
  obtain ⟨k, hk1, hk2⟩ := interval_exists ℓ v (by omega)
  unfold IsWall
  rw [mem_XA_of ℓ r w k hk1 hk2]
  constructor
  · intro hw
    by_contra hne
    push_neg at hne
    have hlt : Sx ℓ k < v := lt_of_le_of_ne hk1 (fun h => hne k h.symm)
    have hu' : off r (w - 1) = v - 1 := by
      rw [hu, show v + n - 1 = (v - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [mem_XA_of ℓ r (w - 1) k (by omega) (by omega)] at hw
    exact hw Iff.rfl
  · rintro ⟨k₀, hk₀⟩
    have hkk : k = k₀ := interval_uniq ℓ k k₀ v hk1 hk2 (by omega) (by have := hℓ k₀; omega)
    subst hkk
    by_cases h0 : k.val = 0
    · have hv0 : v = 0 := by rw [hk₀, h0, Sx_zero]
      have hu' : off r (w - 1) = n - 1 := by
        rw [hu, hv0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hlast : (2 * m - 1) < 2 * m := by omega
      have hS := Sx_succ ℓ (2 * m - 1) hlast
      rw [show 2 * m - 1 + 1 = 2 * m by omega, htop] at hS
      have e1 : Sx ℓ (↑(⟨2 * m - 1, hlast⟩ : Fin (2 * m))) = Sx ℓ (2 * m - 1) := rfl
      have e2 := hℓ ⟨2 * m - 1, hlast⟩
      rw [mem_XA_of ℓ r (w - 1) ⟨2 * m - 1, hlast⟩ (by rw [hu', e1]; omega) (by rw [hu', e1]; omega)]
      rw [h0]
      show ¬ ((2 * m - 1) % 2 = 0 ↔ 0 % 2 = 0)
      omega
    · have hu' : off r (w - 1) = v - 1 := by
        have : 0 < v := by
          have := Sx_lt ℓ 0 k (by omega) (by omega); rw [Sx_zero] at this
          have := hℓ ⟨0, by omega⟩; omega
        rw [hu, show v + n - 1 = (v - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hkm : k.val - 1 < 2 * m := by omega
      have hS := Sx_succ ℓ (k.val - 1) hkm
      rw [show k.val - 1 + 1 = k.val by omega] at hS
      have e1 : Sx ℓ (↑(⟨k.val - 1, hkm⟩ : Fin (2 * m))) = Sx ℓ (k.val - 1) := rfl
      have e2 := hℓ ⟨k.val - 1, hkm⟩
      rw [mem_XA_of ℓ r (w - 1) ⟨k.val - 1, hkm⟩ (by rw [hu', e1]; omega) (by rw [hu', e1]; omega)]
      show ¬ ((k.val - 1) % 2 = 0 ↔ k.val % 2 = 0)
      omega

def wpos (r : Fin n) (k : Fin (2 * m)) : Fin n := r + ((Sx ℓ k : ℕ) : Fin n)

lemma off_wpos (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n) (k : Fin (2 * m)) :
    off r (wpos ℓ r k) = Sx ℓ k := off_add r _ (Sx_lt_n ℓ hsum hℓ k)

lemma Sx_lt_iff (hℓ : ∀ k, 1 ≤ ℓ k) (k k' : Fin (2 * m)) : Sx ℓ k < Sx ℓ k' ↔ k < k' := by
  constructor
  · intro h; by_contra hc; push_neg at hc
    exact absurd (Sx_mono ℓ (Fin.le_def.1 hc)) (by omega)
  · intro h; have := Sx_lt ℓ k k' h k.isLt; simp only [Fin.eta] at this; have := hℓ k; omega

lemma wpos_inj (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n) :
    Function.Injective (wpos ℓ r) := by
  intro k k' h
  have := congrArg (off r) h
  rw [off_wpos ℓ hsum hℓ, off_wpos ℓ hsum hℓ] at this
  rcases lt_trichotomy k k' with h1 | h1 | h1
  · exact absurd this (ne_of_lt ((Sx_lt_iff ℓ hℓ k k').2 h1))
  · exact h1
  · exact absurd this (ne_of_gt ((Sx_lt_iff ℓ hℓ k' k).2 h1))

lemma wall_XA' (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r w : Fin n) :
    IsWall (altSubsystem ℓ r) w ↔ ∃ k : Fin (2 * m), w = wpos ℓ r k := by
  rw [wall_XA ℓ hn hm hsum hℓ r w]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [eq_add_off r w, hk]; rfl
  · rintro ⟨k, rfl⟩; exact ⟨k, off_wpos ℓ hsum hℓ r k⟩

/-- cyclic index interval `[a, b)` in `Fin (2m)` -/
def inCyc (a b k : Fin (2 * m)) : Prop := if a < b then (a ≤ k ∧ k < b) else (a ≤ k ∨ k < b)

instance inCyc_dec (a b k : Fin (2 * m)) : Decidable (inCyc a b k) := by
  unfold inCyc; infer_instance

lemma Sx_eq_sum (a : Fin (2 * m)) : Sx ℓ a = ∑ k : Fin (2 * m), if k < a then ℓ k else 0 := by
  unfold Sx; exact Finset.sum_congr rfl (fun j _ => by simp only [Fin.lt_def])

lemma sum_inCyc (hsum : ∑ k, ℓ k = n) (a b : Fin (2 * m)) :
    (∑ k, if inCyc a b k then ℓ k else 0) + Sx ℓ a = if a < b then Sx ℓ b else n + Sx ℓ b := by
  classical
  rw [Sx_eq_sum, ← Finset.sum_add_distrib]
  unfold inCyc
  split_ifs with hab
  · rw [Sx_eq_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.lt_def, Fin.le_def] at hab ⊢
    split_ifs <;> omega
  · rw [Sx_eq_sum, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Fin.lt_def, Fin.le_def, not_lt] at hab ⊢
    split_ifs <;> omega

lemma off_inj (r x y : Fin n) (h : off r x = off r y) : x = y := by
  rw [eq_add_off r x, eq_add_off r y, h]

lemma rep_off (r : Fin n) (S : ℕ) (hS : S < n) (x : Fin n) :
    r + ((S : ℕ) : Fin n) + (((off r x + n - S) % n : ℕ) : Fin n) = x := by
  apply off_inj r
  rw [add_assoc, ← Nat.cast_add, off_add']
  have h1 := off_lt r x
  rw [mod_two (off r x + n - S) (by omega)]
  split_ifs with h
  · rw [mod_two _ (by omega)]; split_ifs <;> omega
  · rw [mod_two _ (by omega)]; split_ifs <;> omega

lemma off_s_add (r : Fin n) (S L : ℕ) : off r (r + ((S : ℕ) : Fin n) + ((L : ℕ) : Fin n)) = (S + L) % n := by
  rw [add_assoc, ← Nat.cast_add, off_add']

theorem arc_struct (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
    (A : Finset (Fin n)) (s : Fin n) (hs : IsStart A s) (hu : ∀ w, IsStart A w → w = s)
    (hw : ∀ w, IsEp A w → IsWall (altSubsystem ℓ r) w) :
    ∃ a b : Fin (2 * m), a ≠ b ∧ (∀ w, IsEp A w ↔ (w = wpos ℓ r a ∨ w = wpos ℓ r b)) ∧
      IsStart A (wpos ℓ r a) ∧ IsEnd A (wpos ℓ r b) ∧ (∀ k, wpos ℓ r k ∈ A ↔ inCyc a b k) ∧
      A.card = (∑ k, if inCyc a b k then ℓ k else 0) ∧
      ∀ x, x ∈ A ↔ (off r x + n - Sx ℓ a) % n < A.card := by
  obtain ⟨L, hL1, hLn, hmem⟩ := cyc_interval hn A s hs hu
  obtain ⟨a, ha⟩ := (wall_XA' ℓ hn hm hsum hℓ r s).1 (hw s (Or.inl hs))
  have hSa := Sx_lt_n ℓ hsum hℓ a
  set e := s + ((L : ℕ) : Fin n) with he
  have hend : IsEnd A e := by
    constructor
    · have h1 := natCast_add_sub s (L - 1)
      rw [show L - 1 + 1 = L by omega] at h1
      rw [he, h1]; exact (hmem (L - 1) (by omega)).2 (by omega)
    · intro hc; exact absurd ((hmem L hLn).1 hc) (lt_irrefl _)
  obtain ⟨b, hb⟩ := (wall_XA' ℓ hn hm hsum hℓ r e).1 (hw e (Or.inr hend))
  have hSb := Sx_lt_n ℓ hsum hℓ b
  have hoffe : (Sx ℓ a + L) % n = Sx ℓ b := by
    have := off_wpos ℓ hsum hℓ r b
    rw [← hb, he, ha] at this
    unfold wpos at this; rw [off_s_add] at this; exact this
  -- membership via offsets
  have hmemx : ∀ x : Fin n, x ∈ A ↔ (off r x + n - Sx ℓ a) % n < L := by
    intro x
    have hx := rep_off r (Sx ℓ a) hSa x
    conv_lhs => rw [← hx]
    rw [show r + ((Sx ℓ a : ℕ) : Fin n) = s from by rw [ha]; rfl]
    exact hmem _ (Nat.mod_lt _ (by omega))
  have hab : a ≠ b := by
    intro h; subst h
    rw [mod_two _ (by omega)] at hoffe; split_ifs at hoffe <;> omega
  have hsr : r + ((Sx ℓ a : ℕ) : Fin n) = s := by rw [ha]; rfl
  have hcardL : A.card = L := by
    have hA : A = (Finset.range L).image (fun j : ℕ => s + ((j : ℕ) : Fin n)) := by
      ext x; rw [Finset.mem_image]; constructor
      · intro hx
        refine ⟨(off r x + n - Sx ℓ a) % n, Finset.mem_range.2 ((hmemx x).1 hx), ?_⟩
        have := rep_off r (Sx ℓ a) hSa x; rw [hsr] at this; exact this
      · rintro ⟨j, hj, rfl⟩; exact (hmem j (by have := Finset.mem_range.1 hj; omega)).2 (Finset.mem_range.1 hj)
    rw [hA, Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' heq
    simp only at heq
    have h2 := congrArg Fin.val (add_left_cancel heq)
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := Finset.mem_coe.1 hj; rw [Finset.mem_range] at this; omega),
      Nat.mod_eq_of_lt (by have := Finset.mem_coe.1 hj'; rw [Finset.mem_range] at this; omega)] at h2
    exact h2
  refine ⟨a, b, hab, ?_, ha ▸ hs, hb ▸ hend, ?_, ?_, fun x => hcardL ▸ hmemx x⟩
  · intro w
    constructor
    · rintro (hst | hen)
      · left; rw [hu w hst, ha]
      · right
        set c := (off r w + n - Sx ℓ a) % n with hc
        have hcn : c < n := Nat.mod_lt _ (by omega)
        have hwc : s + ((c : ℕ) : Fin n) = w := by
          have := rep_off r (Sx ℓ a) hSa w
          rw [hsr] at this; exact this
        have hc0 : c ≠ 0 := by
          intro h0; apply hen.2; rw [← hwc, h0, Nat.cast_zero, add_zero]; exact hs.1
        have hw1 : w - 1 = s + ((c - 1 : ℕ) : Fin n) := by
          rw [← hwc]; have := natCast_add_sub s (c - 1); rw [show c - 1 + 1 = c by omega] at this
          exact this
        have h1 : ¬ c < L := fun h => hen.2 (by rw [← hwc]; exact (hmem c hcn).2 h)
        have h2 : c - 1 < L := (hmem (c - 1) (by omega)).1 (hw1 ▸ hen.1)
        have hcL : c = L := by omega
        rw [← hwc, hcL, ← he, hb]
    · rintro (h | h)
      · left; rw [h, ← ha]; exact hs
      · right; rw [h, ← hb]; exact hend
  · intro k
    rw [hmemx, off_wpos ℓ hsum hℓ]
    have hSk := Sx_lt_n ℓ hsum hℓ k
    have e1 : a < b ↔ Sx ℓ a < Sx ℓ b := (Sx_lt_iff ℓ hℓ a b).symm
    have e2 : a ≤ k ↔ Sx ℓ a ≤ Sx ℓ k := by rw [← not_lt, ← not_lt, Sx_lt_iff ℓ hℓ]
    have e3 : k < b ↔ Sx ℓ k < Sx ℓ b := (Sx_lt_iff ℓ hℓ k b).symm
    unfold inCyc
    rw [mod_two _ (by omega)] at hoffe
    rw [mod_two _ (by omega)]
    by_cases hab' : a < b
    · rw [if_pos hab', e2, e3]; rw [e1] at hab'; split_ifs at hoffe ⊢ <;> omega
    · rw [if_neg hab', e2, e3]; rw [e1] at hab'; split_ifs at hoffe ⊢ <;> omega
  · have hA : A = (Finset.range L).image (fun j : ℕ => s + ((j : ℕ) : Fin n)) := by
      ext x; rw [Finset.mem_image]; constructor
      · intro hx
        refine ⟨(off r x + n - Sx ℓ a) % n, Finset.mem_range.2 ((hmemx x).1 hx), ?_⟩
        have := rep_off r (Sx ℓ a) hSa x; rw [hsr] at this; exact this
      · rintro ⟨j, hj, rfl⟩; exact (hmem j (by have := Finset.mem_range.1 hj; omega)).2 (Finset.mem_range.1 hj)
    rw [hA, Finset.card_image_of_injOn, Finset.card_range]
    · have := sum_inCyc ℓ hsum a b
      have e1 : a < b ↔ Sx ℓ a < Sx ℓ b := (Sx_lt_iff ℓ hℓ a b).symm
      rw [mod_two _ (by omega)] at hoffe
      by_cases hab' : a < b
      · rw [if_pos hab'] at this; rw [e1] at hab'; split_ifs at hoffe <;> omega
      · rw [if_neg hab'] at this; rw [e1] at hab'; split_ifs at hoffe <;> omega
    · intro j hj j' hj' heq
      simp only at heq
      have h2 := congrArg Fin.val (add_left_cancel heq)
      rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by have := Finset.mem_coe.1 hj; rw [Finset.mem_range] at this; omega),
        Nat.mod_eq_of_lt (by have := Finset.mem_coe.1 hj'; rw [Finset.mem_range] at this; omega)] at h2
      exact h2

def ArcAB (r : Fin n) (A : Finset (Fin n)) (a b : Fin (2 * m)) : Prop :=
  a ≠ b ∧ (∀ w, IsEp A w ↔ (w = wpos ℓ r a ∨ w = wpos ℓ r b)) ∧
      IsStart A (wpos ℓ r a) ∧ IsEnd A (wpos ℓ r b) ∧ (∀ k, wpos ℓ r k ∈ A ↔ inCyc a b k) ∧
      A.card = (∑ k, if inCyc a b k then ℓ k else 0) ∧
      ∀ x, x ∈ A ↔ (off r x + n - Sx ℓ a) % n < A.card

lemma arcAB_exists (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
    (D : Finset (Finset (Fin n))) (hD : IsRD (altSubsystem ℓ r) D) (A : Finset (Fin n)) (hA : A ∈ D) :
    ∃ p : Fin (2 * m) × Fin (2 * m), ArcAB ℓ r A p.1 p.2 := by
  obtain ⟨s, hs, hu⟩ := hD.uniq A hA
  obtain ⟨a, b, h⟩ := arc_struct ℓ hn hm hsum hℓ r A s hs hu (hD.wall A hA)
  exact ⟨(a, b), h⟩

def abOf (hm : 1 ≤ m) (r : Fin n) (A : Finset (Fin n)) : Fin (2 * m) × Fin (2 * m) :=
  @Classical.epsilon _ ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    (fun p : Fin (2 * m) × Fin (2 * m) => ArcAB ℓ r A p.1 p.2)

lemma abOf_spec (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
    (D : Finset (Finset (Fin n))) (hD : IsRD (altSubsystem ℓ r) D) (A : Finset (Fin n)) (hA : A ∈ D) :
    ArcAB ℓ r A (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 :=
  @Classical.epsilon_spec _ _ (arcAB_exists ℓ hn hm hsum hℓ r D hD A hA)

def chordOf (hm : 1 ≤ m) (r : Fin n) (A : Finset (Fin n)) : Fin (2 * m) × Fin (2 * m) :=
  (min (abOf ℓ hm r A).1 (abOf ℓ hm r A).2, max (abOf ℓ hm r A).1 (abOf ℓ hm r A).2)

open Classical in
def faceOf (r : Fin n) (D : Finset (Finset (Fin n))) : Finset (Fin (2 * m)) :=
  Finset.univ.filter (fun k => ∀ A ∈ D, wpos ℓ r k ∉ A)

def toDiag (hm : 1 ≤ m) (r : Fin n) (D : Finset (Finset (Fin n))) : DiagramData m :=
  (D.image (chordOf ℓ hm r), faceOf ℓ r D)

lemma inCyc_iff (a b k : Fin (2 * m)) (hab : a ≠ b) :
    inCyc a b k ↔ (chordInside (min a b, max a b) k ↔ a < b) := by
  unfold inCyc chordInside
  simp only
  rcases lt_or_gt_of_ne hab with h | h
  · rw [if_pos h, min_eq_left h.le, max_eq_right h.le]; simp [h]
  · rw [if_neg (not_lt.2 h.le), min_eq_right h.le, max_eq_left h.le]
    simp only [Fin.lt_def, Fin.le_def] at h ⊢
    constructor
    · intro h'; omega
    · intro h'; omega

section Diag
variable (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
  (D : Finset (Finset (Fin n))) (hD : IsRD (altSubsystem ℓ r) D)
include hn hm hsum hℓ hD

lemma chord_inj : Set.InjOn (chordOf ℓ hm r) D := by
  intro A hA A' hA' he
  by_contra hne
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  have s2 := abOf_spec ℓ hn hm hsum hℓ r D hD A' hA'
  set a := (abOf ℓ hm r A).1; set b := (abOf ℓ hm r A).2
  set a' := (abOf ℓ hm r A').1; set b' := (abOf ℓ hm r A').2
  have hmin : min a b = min a' b' := congrArg Prod.fst he
  have hmax : max a b = max a' b' := congrArg Prod.snd he
  have ha : a = a' ∨ a = b' := by
    rcases le_total a b with h | h
    · rw [← min_eq_left h, hmin]; exact min_choice a' b'
    · rw [← max_eq_left h, hmax]; exact max_choice a' b'
  have hep : IsEp A' (wpos ℓ r a) := by
    rw [s2.2.1]; rcases ha with h | h
    · left; rw [h]
    · right; rw [h]
  exact hD.sep A hA A' hA' hne _ (Or.inl s1.2.2.1) hep

lemma face_nonempty : (faceOf ℓ r D).Nonempty := by
  classical
  rcases D.eq_empty_or_nonempty with h | h
  · refine ⟨⟨0, by omega⟩, ?_⟩
    unfold faceOf; simp [h]
  · obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image D Finset.card h
    have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
    refine ⟨(abOf ℓ hm r A).2, ?_⟩
    unfold faceOf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro A' hA' hmem
    have hend := s1.2.2.2.1
    by_cases hAA : A' = A
    · subst hAA; exact hend.2 hmem
    · rcases hD.lam A hA A' hA' with h1 | h1 | h1
      · have hc : A.card ≤ A'.card := Finset.card_le_card h1
        have := hmax A' hA'
        exact hAA (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
      · exact hend.2 (h1 hmem)
      · have hn1 : wpos ℓ r (abOf ℓ hm r A).2 - 1 ∉ A' :=
          fun h' => Finset.disjoint_left.1 h1 hend.1 h'
        exact hD.sep A hA A' hA' (Ne.symm hAA) _ (Or.inr hend) (Or.inl ⟨hmem, hn1⟩)

lemma away_eq (A : Finset (Fin n)) (hA : A ∈ D) :
    awayArcs (chordOf ℓ hm r A) (faceOf ℓ r D) = Finset.univ.filter (fun k => wpos ℓ r k ∈ A) := by
  classical
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  obtain ⟨j₀, hj₀⟩ := face_nonempty ℓ hn hm hsum hℓ r D hD
  set a := (abOf ℓ hm r A).1; set b := (abOf ℓ hm r A).2
  have hab := s1.1
  have hF : ∀ j ∈ faceOf ℓ r D, (chordInside (chordOf ℓ hm r A) j ↔ ¬ a < b) := by
    intro j hj
    unfold faceOf at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 : ¬ inCyc a b j := fun h => hj A hA ((s1.2.2.2.2.1 j).2 h)
    rw [inCyc_iff a b j hab] at h1
    unfold chordOf; tauto
  have hex : (∃ j ∈ faceOf ℓ r D, chordInside (chordOf ℓ hm r A) j) ↔ ¬ a < b := by
    constructor
    · rintro ⟨j, hj, hc⟩; exact (hF j hj).1 hc
    · intro h; exact ⟨j₀, hj₀, (hF j₀ hj₀).2 h⟩
  ext k
  unfold awayArcs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hex, s1.2.2.2.2.1 k, inCyc_iff a b k hab]
  unfold chordOf
  tauto

lemma chord_ep (A : Finset (Fin n)) (hA : A ∈ D) :
    IsEp A (wpos ℓ r (chordOf ℓ hm r A).1) ∧ IsEp A (wpos ℓ r (chordOf ℓ hm r A).2) := by
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  unfold chordOf
  constructor
  · rw [s1.2.1]; rcases min_choice (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 with h | h <;> rw [h] <;> simp
  · rw [s1.2.1]; rcases max_choice (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 with h | h <;> rw [h] <;> simp

lemma ep_chord (A : Finset (Fin n)) (hA : A ∈ D) (k : Fin (2 * m)) (h : IsEp A (wpos ℓ r k)) :
    (chordOf ℓ hm r A).1 = k ∨ (chordOf ℓ hm r A).2 = k := by
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  rw [s1.2.1] at h
  have hk : k = (abOf ℓ hm r A).1 ∨ k = (abOf ℓ hm r A).2 := by
    rcases h with h | h
    · left; exact wpos_inj ℓ hsum hℓ r h
    · right; exact wpos_inj ℓ hsum hℓ r h
  unfold chordOf
  rcases le_total (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 with h2 | h2
  · rw [min_eq_left h2, max_eq_right h2]; rcases hk with h | h
    · left; exact h.symm
    · right; exact h.symm
  · rw [min_eq_right h2, max_eq_left h2]; rcases hk with h | h
    · right; exact h.symm
    · left; exact h.symm

lemma mem_iff_chord (A : Finset (Fin n)) (hA : A ∈ D) (k : Fin (2 * m)) :
    wpos ℓ r k ∈ A ↔ (chordInside (chordOf ℓ hm r A) k ↔ (abOf ℓ hm r A).1 < (abOf ℓ hm r A).2) := by
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  rw [s1.2.2.2.2.1 k, inCyc_iff _ _ k s1.1]; rfl

lemma card_count : 2 * D.card + (cuts (altSubsystem ℓ r) D).card = 2 * m := by
  classical
  set X := altSubsystem ℓ r
  have spec := fun A hA => abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  set st := D.image (fun A => wpos ℓ r (abOf ℓ hm r A).1)
  set en := D.image (fun A => wpos ℓ r (abOf ℓ hm r A).2)
  have hW : Finset.univ.filter (fun w => IsWall X w) = (st ∪ en) ∪ cuts X D := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, st, en,
      Finset.mem_image]
    constructor
    · intro hw
      by_cases hc : ∀ A ∈ D, ¬ IsEp A w
      · right; unfold cuts; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw, hc⟩
      · push_neg at hc
        obtain ⟨A, hA, hep⟩ := hc
        rw [(spec A hA).2.1] at hep
        left; rcases hep with h | h
        · left; exact ⟨A, hA, h.symm⟩
        · right; exact ⟨A, hA, h.symm⟩
    · rintro ((⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) | hc)
      · exact hD.wall A hA _ (Or.inl (spec A hA).2.2.1)
      · exact hD.wall A hA _ (Or.inr (spec A hA).2.2.2.1)
      · unfold cuts at hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; exact hc.1
  have hWc : (Finset.univ.filter (fun w => IsWall X w)).card = 2 * m := by
    have : Finset.univ.filter (fun w => IsWall X w) = Finset.univ.image (wpos ℓ r) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [wall_XA' ℓ hn hm hsum hℓ r w]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    rw [this, Finset.card_image_of_injective _ (wpos_inj ℓ hsum hℓ r), Finset.card_univ, Fintype.card_fin]
  have hst : st.card = D.card := by
    apply Finset.card_image_of_injOn
    intro A hA A' hA' he
    by_contra hne
    have he' : wpos ℓ r (abOf ℓ hm r A).1 = wpos ℓ r (abOf ℓ hm r A').1 := he
    exact hD.sep A hA A' hA' hne _ (Or.inl (spec A hA).2.2.1) (he' ▸ Or.inl (spec A' hA').2.2.1)
  have hen : en.card = D.card := by
    apply Finset.card_image_of_injOn
    intro A hA A' hA' he
    by_contra hne
    have he' : wpos ℓ r (abOf ℓ hm r A).2 = wpos ℓ r (abOf ℓ hm r A').2 := he
    exact hD.sep A hA A' hA' hne _ (Or.inr (spec A hA).2.2.2.1) (he' ▸ Or.inr (spec A' hA').2.2.2.1)
  have hd1 : Disjoint st en := by
    rw [Finset.disjoint_left]
    rintro w hw1 hw2
    simp only [st, en, Finset.mem_image] at hw1 hw2
    obtain ⟨A, hA, rfl⟩ := hw1
    obtain ⟨A', hA', he⟩ := hw2
    by_cases hAA : A = A'
    · subst hAA; exact (spec A hA).1 (wpos_inj ℓ hsum hℓ r he.symm)
    · exact hD.sep A hA A' hA' hAA _ (Or.inl (spec A hA).2.2.1) (he ▸ Or.inr (spec A' hA').2.2.2.1)
  have hd2 : Disjoint (st ∪ en) (cuts X D) := by
    rw [Finset.disjoint_left]
    intro w hw hc
    unfold cuts at hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_union, st, en, Finset.mem_image] at hw
    rcases hw with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩
    · exact hc.2 A hA (Or.inl (spec A hA).2.2.1)
    · exact hc.2 A hA (Or.inr (spec A hA).2.2.2.1)
  rw [← hWc, hW, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hst, hen]
  ring

theorem toDiag_mem : IsAnnulusDiagram m (cuts (altSubsystem ℓ r) D).card (toDiag ℓ hm r D) := by
  classical
  have spec := fun A hA => abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  constructor
  · intro c hc
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hc
    unfold chordOf; exact min_lt_max.2 (spec A hA).1
  · intro c hc c' hc' hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hc'
    have hAA : A ≠ A' := fun h => hne (h ▸ rfl)
    have e1 := chord_ep ℓ hn hm hsum hℓ r D hD A hA
    have e2 := chord_ep ℓ hn hm hsum hℓ r D hD A' hA'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact hD.sep A hA A' hA' hAA _ e1.1 (h ▸ e2.1)
    · exact hD.sep A hA A' hA' hAA _ e1.1 (h ▸ e2.2)
    · exact hD.sep A hA A' hA' hAA _ e1.2 (h ▸ e2.1)
    · exact hD.sep A hA A' hA' hAA _ e1.2 (h ▸ e2.2)
  · intro c hc c' hc' hcross
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨h1, h2, h3⟩ := hcross
    have m1 := mem_iff_chord ℓ hn hm hsum hℓ r D hD A hA
    have m2 := mem_iff_chord ℓ hn hm hsum hℓ r D hD A' hA'
    set c := chordOf ℓ hm r A
    set c' := chordOf ℓ hm r A'
    set P := (abOf ℓ hm r A).1 < (abOf ℓ hm r A).2
    set P' := (abOf ℓ hm r A').1 < (abOf ℓ hm r A').2
    have hlt : c.1 < c.2 := by unfold c chordOf; exact min_lt_max.2 (spec A hA).1
    have hlt' : c'.1 < c'.2 := by unfold c' chordOf; exact min_lt_max.2 (spec A' hA').1
    have q1 : chordInside c c.1 := ⟨le_rfl, hlt⟩
    have q2 : ¬ chordInside c' c.1 := fun h => absurd h.1 (not_le.2 h1)
    have q3 : chordInside c c'.1 := ⟨h1.le, h2⟩
    have q4 : chordInside c' c'.1 := ⟨le_rfl, hlt'⟩
    have q5 : ¬ chordInside c c.2 := fun h => lt_irrefl _ h.2
    have q6 : chordInside c' c.2 := ⟨h2.le, h3⟩
    have q7 : ¬ chordInside c c'.2 := fun h => absurd h.2 (not_lt.2 h3.le)
    have q8 : ¬ chordInside c' c'.2 := fun h => lt_irrefl _ h.2
    have b1 := (m1 c.1).trans (iff_true_left q1)
    have b2 := (m2 c.1).trans (iff_false_left q2)
    have b3 := (m1 c'.1).trans (iff_true_left q3)
    have b4 := (m2 c'.1).trans (iff_true_left q4)
    have b5 := (m1 c.2).trans (iff_false_left q5)
    have b6 := (m2 c.2).trans (iff_true_left q6)
    have b7 := (m1 c'.2).trans (iff_false_left q7)
    have b8 := (m2 c'.2).trans (iff_false_left q8)
    clear m1 m2
    rcases hD.lam A hA A' hA' with hs | hs | hs
    · by_cases hP : P <;> by_cases hP' : P'
      · exact (b2.1 (hs (b1.2 hP))) hP'
      · exact hP' (b4.1 (hs (b3.2 hP)))
      · exact (b8.1 (hs (b7.2 hP))) hP'
      · exact hP' (b6.1 (hs (b5.2 hP)))
    · by_cases hP : P <;> by_cases hP' : P'
      · exact (b5.1 (hs (b6.2 hP'))) hP
      · exact (b7.1 (hs (b8.2 hP'))) hP
      · exact hP (b3.1 (hs (b4.2 hP')))
      · exact hP (b1.1 (hs (b2.2 hP')))
    · by_cases hP : P <;> by_cases hP' : P'
      · exact Finset.disjoint_left.1 hs (b3.2 hP) (b4.2 hP')
      · exact Finset.disjoint_left.1 hs (b1.2 hP) (b2.2 hP')
      · exact Finset.disjoint_left.1 hs (b5.2 hP) (b6.2 hP')
      · exact Finset.disjoint_left.1 hs (b7.2 hP) (b8.2 hP')
  · show 2 * (D.image (chordOf ℓ hm r)).card + _ = 2 * m
    rw [Finset.card_image_of_injOn (chord_inj ℓ hn hm hsum hℓ r D hD)]
    exact card_count ℓ hn hm hsum hℓ r D hD
  · exact face_nonempty ℓ hn hm hsum hℓ r D hD
  · intro j hj k
    show k ∈ faceOf ℓ r D ↔ ∀ c ∈ D.image (chordOf ℓ hm r), (chordInside c j ↔ chordInside c k)
    change j ∈ faceOf ℓ r D at hj
    unfold faceOf at hj ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_image] at hj ⊢
    constructor
    · intro hk A hA
      have a1 := (mem_iff_chord ℓ hn hm hsum hℓ r D hD A hA j)
      have a2 := (mem_iff_chord ℓ hn hm hsum hℓ r D hD A hA k)
      have := hj A hA; have := hk A hA; tauto
    · intro H A hA
      have a1 := (mem_iff_chord ℓ hn hm hsum hℓ r D hD A hA j)
      have a2 := (mem_iff_chord ℓ hn hm hsum hℓ r D hD A hA k)
      have := hj A hA; have := H hA; tauto
  · intro k hk
    show k ∈ faceOf ℓ r D
    unfold faceOf; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnep : ∀ A ∈ D, ¬ IsEp A (wpos ℓ r k) := by
      intro A hA hep
      have := hk (chordOf ℓ hm r A) (Finset.mem_image_of_mem _ hA)
      rcases ep_chord ℓ hn hm hsum hℓ r D hD A hA k hep with h | h
      · exact this.1 h
      · exact this.2 h
    have hwall : IsWall (altSubsystem ℓ r) (wpos ℓ r k) := (wall_XA' ℓ hn hm hsum hℓ r _).2 ⟨k, rfl⟩
    intro A hA hmem
    have hni := hD.cut _ hwall hnep A hA
    apply hnep A hA
    left; exact ⟨hmem, fun h => hni ⟨hmem, h⟩⟩

theorem toDiag_weight (q : ℕ) : diagramWeight q ℓ (toDiag ℓ hm r D) = wD q D := by
  classical
  unfold diagramWeight wD toDiag
  simp only
  rw [Finset.prod_image (chord_inj ℓ hn hm hsum hℓ r D hD)]
  refine Finset.prod_congr rfl (fun A hA => ?_)
  rw [away_eq ℓ hn hm hsum hℓ r D hD A hA, Finset.sum_filter]
  have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
  rw [s1.2.2.2.2.2.1]
  congr 2
  exact Finset.sum_congr rfl (fun k _ => by rw [if_congr (s1.2.2.2.2.1 k) rfl rfl])

end Diag

theorem toDiag_inj (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
    (D D' : Finset (Finset (Fin n))) (hD : IsRD (altSubsystem ℓ r) D) (hD' : IsRD (altSubsystem ℓ r) D')
    (he : toDiag ℓ hm r D = toDiag ℓ hm r D') : D = D' := by
  classical
  have key : ∀ (D D' : Finset (Finset (Fin n))), IsRD (altSubsystem ℓ r) D → IsRD (altSubsystem ℓ r) D' →
      toDiag ℓ hm r D = toDiag ℓ hm r D' → D ⊆ D' := by
    intro D D' hD hD' he A hA
    have hc : chordOf ℓ hm r A ∈ D'.image (chordOf ℓ hm r) := by
      have : chordOf ℓ hm r A ∈ (toDiag ℓ hm r D).1 := Finset.mem_image_of_mem _ hA
      rw [he] at this; exact this
    obtain ⟨A', hA', hcA⟩ := Finset.mem_image.1 hc
    have hF : faceOf ℓ r D = faceOf ℓ r D' := congrArg Prod.snd he
    have hmem : ∀ k, wpos ℓ r k ∈ A ↔ wpos ℓ r k ∈ A' := by
      intro k
      have e1 := away_eq ℓ hn hm hsum hℓ r D hD A hA
      have e2 := away_eq ℓ hn hm hsum hℓ r D' hD' A' hA'
      rw [hcA, ← hF] at e2
      rw [e2] at e1
      have := congrArg (fun S => k ∈ S) e1
      simpa using this.symm
    have s1 := abOf_spec ℓ hn hm hsum hℓ r D hD A hA
    have s2 := abOf_spec ℓ hn hm hsum hℓ r D' hD' A' hA'
    have hcard : A.card = A'.card := by
      rw [s1.2.2.2.2.2.1, s2.2.2.2.2.2.1]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [if_congr ((s1.2.2.2.2.1 k).symm.trans ((hmem k).trans (s2.2.2.2.2.1 k))) rfl rfl]
    have ha : (abOf ℓ hm r A').1 = (abOf ℓ hm r A).1 := by
      have hmin : min (abOf ℓ hm r A').1 (abOf ℓ hm r A').2 = min (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 :=
        congrArg Prod.fst hcA
      have hmax : max (abOf ℓ hm r A').1 (abOf ℓ hm r A').2 = max (abOf ℓ hm r A).1 (abOf ℓ hm r A).2 :=
        congrArg Prod.snd hcA
      have hor : (abOf ℓ hm r A').1 = (abOf ℓ hm r A).1 ∨ (abOf ℓ hm r A').1 = (abOf ℓ hm r A).2 := by
        rcases le_total (abOf ℓ hm r A').1 (abOf ℓ hm r A').2 with h | h
        · rw [← min_eq_left h, hmin]; exact min_choice _ _
        · rw [← max_eq_left h, hmax]; exact max_choice _ _
      rcases hor with h | h
      · exact h
      · exfalso
        have h1 : wpos ℓ r (abOf ℓ hm r A').1 ∈ A' := s2.2.2.1.1
        rw [← hmem, h] at h1
        exact s1.2.2.2.1.2 h1
    have : A = A' := by
      ext x
      rw [s1.2.2.2.2.2.2 x, s2.2.2.2.2.2.2 x, ha, hcard]
    rw [this]; exact hA'
  exact Finset.Subset.antisymm (key D D' hD hD' he) (key D' D hD' hD he.symm)

lemma diagramWeight_nonneg (q : ℕ) (d : DiagramData m) : 0 ≤ diagramWeight q ℓ d := by
  unfold diagramWeight; exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem Psi_XA_le (hn : 2 ≤ n) (hm : 1 ≤ m) (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n)
    (q : ℕ) (h : Fin n → ℝ) (α : ℝ) (hα : 0 ≤ α) (hh0 : ∀ x, 0 ≤ h x) (hhα : ∀ x, h x ≤ α) :
    Psi q h (altSubsystem ℓ r) ≤ ∑ k ∈ Finset.range (m + 1), vartheta q m ℓ (2 * k) * α ^ (2 * k) := by
  classical
  set X := altSubsystem ℓ r
  unfold Psi
  have step1 : ∑ D ∈ RDs X, wD q D * ∏ w ∈ cuts X D, h w ≤
      ∑ D ∈ RDs X, wD q D * α ^ (cuts X D).card := by
    refine Finset.sum_le_sum (fun D _ => mul_le_mul_of_nonneg_left ?_ (wD_nonneg q D))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun x _ => hh0 x) (fun x _ => hhα x)
  refine step1.trans ?_
  have hmaps : ∀ D ∈ RDs X, (cuts X D).card / 2 ∈ Finset.range (m + 1) := by
    intro D hD
    have : 2 * D.card + (cuts X D).card = 2 * m := card_count ℓ hn hm hsum hℓ r D (rds_mem.1 hD)
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hcut : ∀ D ∈ (RDs X).filter (fun D => (cuts X D).card / 2 = k), (cuts X D).card = 2 * k := by
    intro D hD
    rw [Finset.mem_filter] at hD
    have : 2 * D.card + (cuts X D).card = 2 * m := card_count ℓ hn hm hsum hℓ r D (rds_mem.1 hD.1)
    omega
  calc ∑ D ∈ (RDs X).filter (fun D => (cuts X D).card / 2 = k), wD q D * α ^ (cuts X D).card
      = ∑ D ∈ (RDs X).filter (fun D => (cuts X D).card / 2 = k),
          diagramWeight q ℓ (toDiag ℓ hm r D) * α ^ (2 * k) := by
        refine Finset.sum_congr rfl (fun D hD => ?_)
        rw [hcut D hD, toDiag_weight ℓ hn hm hsum hℓ r D (rds_mem.1 (Finset.mem_filter.1 hD).1)]
    _ = (∑ d ∈ ((RDs X).filter (fun D => (cuts X D).card / 2 = k)).image (toDiag ℓ hm r),
          diagramWeight q ℓ d) * α ^ (2 * k) := by
        rw [Finset.sum_mul, Finset.sum_image]
        intro D hD D' hD' he
        exact toDiag_inj ℓ hn hm hsum hℓ r D D' (rds_mem.1 (Finset.mem_filter.1 hD).1)
          (rds_mem.1 (Finset.mem_filter.1 hD').1) he
    _ ≤ vartheta q m ℓ (2 * k) * α ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hα _)
        unfold vartheta
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hd
          unfold annulusDiagrams
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have := toDiag_mem ℓ hn hm hsum hℓ r D (rds_mem.1 (Finset.mem_filter.1 hD).1)
          rw [hcut D hD] at this; exact this
        · intro d _ _; exact diagramWeight_nonneg ℓ q d

end Alt

/-! ## brickwork gate geometry -/

section Geo
open DisjointSubsys

lemma fst_val (b : Bool) (j : Fin (n / 2)) :
    (gateFst n b j).val = if b then 2 * j.val else 2 * j.val + 1 := by
  unfold gateFst; simp only

lemma snd_val (b : Bool) (j : Fin (n / 2)) :
    (gateSnd n b j).val = if b then 2 * j.val + 1 else (2 * j.val + 2) % n := by
  unfold gateSnd; simp only

lemma snd_eq_fst_add (hn : 2 ≤ n) (he : Even n) (b : Bool) (j : Fin (n / 2)) :
    gateSnd n b j = gateFst n b j + 1 := by
  obtain ⟨K, hK⟩ := he
  have hj := j.isLt
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega), snd_val, fst_val]
  cases b
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]; rw [Nat.mod_eq_of_lt (by omega)]

lemma mod_snd (he : Even n) (j : Fin (n / 2)) :
    (2 * j.val + 2) % n = if 2 * j.val + 2 < n then 2 * j.val + 2 else 0 := by
  obtain ⟨K, hK⟩ := he
  have hj := j.isLt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show 2 * j.val + 2 = n by omega, Nat.mod_self]

lemma pair_disj (hn : 2 ≤ n) (he : Even n) (b : Bool) (j j' : Fin (n / 2)) (hne : j ≠ j') :
    gateFst n b j ≠ gateFst n b j' ∧ gateFst n b j ≠ gateSnd n b j' ∧
    gateSnd n b j ≠ gateFst n b j' ∧ gateSnd n b j ≠ gateSnd n b j' := by
  have hm1 := mod_snd he j
  have hm2 := mod_snd he j'
  obtain ⟨K, hK⟩ := he
  have hj := j.isLt; have hj' := j'.isLt
  have hv : j.val ≠ j'.val := fun h => hne (Fin.ext h)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have h2 := congrArg Fin.val h
    simp only [fst_val, snd_val] at h2
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, hm1, hm2] at h2 <;>
      (try split_ifs at h2) <;> omega

lemma snd_parity (he : Even n) (b : Bool) (j : Fin (n / 2)) :
    (gateSnd n b j).val % 2 = if b then 1 else 0 := by
  have hm1 := mod_snd he j
  obtain ⟨K, hK⟩ := he
  have hj := j.isLt
  rw [snd_val]
  cases b
  · simp only [Bool.false_eq_true, if_false, hm1]; split_ifs <;> omega
  · simp only [if_true]; omega

lemma internal_cover (hn : 2 ≤ n) (he : Even n) (b : Bool) (x : Fin n)
    (hx : x.val % 2 = if b then 1 else 0) : ∃ j : Fin (n / 2), gateSnd n b j = x := by
  obtain ⟨K, hK⟩ := he
  have hxv := x.isLt
  cases b
  · simp only [Bool.false_eq_true, if_false] at hx
    by_cases h0 : x.val = 0
    · refine ⟨⟨K - 1, by omega⟩, Fin.ext ?_⟩
      rw [snd_val]; simp only [Bool.false_eq_true, if_false]
      rw [show 2 * (K - 1) + 2 = n by omega, Nat.mod_self, h0]
    · refine ⟨⟨x.val / 2 - 1, by omega⟩, Fin.ext ?_⟩
      rw [snd_val]; simp only [Bool.false_eq_true, if_false]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [if_true] at hx
    refine ⟨⟨x.val / 2, by omega⟩, Fin.ext ?_⟩
    rw [snd_val]; simp only [if_true]; omega

end Geo

/-! ## layer transfer via single gates -/

section LayerB
open DisjointSubsys

def wtB (q : ℕ) (c : Bool × Bool) (e : Bool) : ℝ :=
  if c.1 = c.2 then (if e = c.1 then 1 else 0) else ppB q

def cX (b : Bool) (X : Finset (Fin n)) (j : Fin (n / 2)) : Bool × Bool :=
  (decide (gateFst n b j ∈ X), decide (gateSnd n b j ∈ X))

def prs (b : Bool) (j : Fin (n / 2)) : Finset (Fin n) := {gateFst n b j, gateSnd n b j}

def setPair (b : Bool) (X : Finset (Fin n)) (j : Fin (n / 2)) (e : Bool) : Finset (Fin n) :=
  if e then X ∪ prs b j else X \ prs b j

lemma Psi_nowall (q : ℕ) (h h' : Fin n → ℝ) (β : Fin n) (hh' : ∀ x, x ≠ β → h' x = h x)
    (X : Finset (Fin n)) (hw : ¬ IsWall X β) : Psi q h X = Psi q h' X := by
  unfold Psi
  refine Finset.sum_congr rfl (fun D _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun w hw' => ?_)
  unfold cuts at hw'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
  exact (hh' w (fun h => hw (h ▸ hw'.1))).symm

theorem gate1 (hn : 2 ≤ n) (he : Even n) (q : ℕ) (hq : 0 < q) (b : Bool) (j : Fin (n / 2))
    (h h' : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x) (hh' : ∀ x, x ≠ gateSnd n b j → h' x = h x)
    (hβ : ppB q * h (gateSnd n b j + 1) + ppB q * h (gateSnd n b j - 1) ≤ h' (gateSnd n b j))
    (X : Finset (Fin n)) :
    ∑ e : Bool, wtB q (cX b X j) e * Psi q h (setPair b X j e) ≤ Psi q h' X := by
  classical
  set β := gateSnd n b j
  have ha : gateFst n b j = β - 1 := by
    rw [show β = gateFst n b j + 1 from snd_eq_fst_add hn he b j]; simp
  rw [Fintype.sum_bool]
  unfold wtB cX setPair prs
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [ha]
  by_cases hw : IsWall X β
  · have hw' := hw
    unfold IsWall at hw'
    have hne : decide (β - 1 ∈ X) ≠ decide (β ∈ X) := by
      intro h; apply hw'; simpa using h
    rw [if_neg hne, if_neg hne]
    have key := gate_super X β hn q hq h h' hh hh' hβ hw
    by_cases ha' : β - 1 ∈ X
    · have hb : β ∉ X := fun h => hw' ⟨fun _ => h, fun _ => ha'⟩
      have e1 : X ∪ {β - 1, β} = Xp X β := by
        unfold Xp setv; rw [if_pos ha']; ext x; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · rintro (h | h | h)
          · exact Or.inr h
          · exact Or.inr (h ▸ ha')
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
      have e2 : X \ {β - 1, β} = Xm X β := by
        unfold Xm setv; rw [if_neg hb]; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨hx, h1, _⟩; exact ⟨h1, hx⟩
        · rintro ⟨h1, hx⟩; exact ⟨hx, h1, fun h => hb (h ▸ hx)⟩
      rw [e1, e2]; linarith
    · have hb : β ∈ X := by
        by_contra hb; exact hw' ⟨fun h => absurd h ha', fun h => absurd h hb⟩
      have e1 : X ∪ {β - 1, β} = Xm X β := by
        unfold Xm setv; rw [if_pos hb]; ext x; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · rintro (h | h | h)
          · exact Or.inr h
          · exact Or.inl h
          · exact Or.inr (h ▸ hb)
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
      have e2 : X \ {β - 1, β} = Xp X β := by
        unfold Xp setv; rw [if_neg ha']; ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨hx, _, h2⟩; exact ⟨h2, hx⟩
        · rintro ⟨h2, hx⟩; exact ⟨hx, fun h => ha' (h ▸ hx), h2⟩
      rw [e1, e2]; linarith
  · rw [← Psi_nowall q h h' β hh' X hw]
    have hw' : (β - 1 ∈ X ↔ β ∈ X) := by unfold IsWall at hw; tauto
    have heq : decide (β - 1 ∈ X) = decide (β ∈ X) := by simp [hw']
    rw [if_pos heq, if_pos heq]
    by_cases hb : β ∈ X
    · have ha' : β - 1 ∈ X := hw'.2 hb
      have e1 : X ∪ {β - 1, β} = X := by
        apply Finset.union_eq_left.2; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      rw [e1]; simp only [ha', decide_true, if_true, one_mul, Bool.false_eq_true, if_false, zero_mul,
        add_zero, le_refl]
    · have ha' : β - 1 ∉ X := fun h => hb (hw'.1 h)
      have e1 : X \ {β - 1, β} = X := by
        apply Finset.sdiff_eq_self_of_disjoint; rw [Finset.disjoint_left]; intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'; rcases hx' with rfl | rfl
        · exact ha' hx
        · exact hb hx
      rw [e1]; simp only [ha', decide_false, Bool.true_eq_false, if_false, zero_mul, if_true, one_mul,
        zero_add, le_refl]

def setS (b : Bool) (X : Finset (Fin n)) (U S : Finset (Fin (n / 2))) : Finset (Fin n) :=
  (X \ U.biUnion (prs b)) ∪ S.biUnion (prs b)

def GU (q : ℕ) (b : Bool) (F : Finset (Fin n) → ℝ) (U : Finset (Fin (n / 2))) (X : Finset (Fin n)) : ℝ :=
  ∑ S ∈ U.powerset, (∏ j ∈ U, wtB q (cX b X j) (decide (j ∈ S))) * F (setS b X U S)

lemma prs_disj (hn : 2 ≤ n) (he : Even n) (b : Bool) (i j : Fin (n / 2)) (hij : i ≠ j) (x : Fin n)
    (hx : x ∈ prs b i) : x ∉ prs b j := by
  have := pair_disj hn he b i j hij
  unfold prs at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl <;> tauto

lemma cX_setPair (hn : 2 ≤ n) (he : Even n) (b : Bool) (X : Finset (Fin n)) (i j : Fin (n / 2))
    (hij : j ≠ i) (e : Bool) : cX b (setPair b X i e) j = cX b X j := by
  have h1 : gateFst n b j ∉ prs b i := prs_disj hn he b j i hij _ (by simp [prs])
  have h2 : gateSnd n b j ∉ prs b i := prs_disj hn he b j i hij _ (by simp [prs])
  unfold cX setPair
  cases e <;> simp [h1, h2]

lemma setS_insert_f (hn : 2 ≤ n) (he : Even n) (b : Bool) (X : Finset (Fin n)) (i : Fin (n / 2))
    (U S : Finset (Fin (n / 2))) :
    setS b X (insert i U) S = setS b (setPair b X i false) U S := by
  unfold setS setPair
  simp only [Bool.false_eq_true, if_false, Finset.biUnion_insert]
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

lemma setS_insert_t (hn : 2 ≤ n) (he : Even n) (b : Bool) (X : Finset (Fin n)) (i : Fin (n / 2))
    (U S : Finset (Fin (n / 2))) (hi : i ∉ U) :
    setS b X (insert i U) (insert i S) = setS b (setPair b X i true) U S := by
  unfold setS setPair
  simp only [if_true, Finset.biUnion_insert]
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro (⟨hx, h1⟩ | h | h)
    · left; exact ⟨Or.inl hx, fun h => h1 (Or.inr h)⟩
    · by_cases hU : ∃ a ∈ U, x ∈ prs b a
      · obtain ⟨a, ha, hxa⟩ := hU
        exact absurd hxa (prs_disj hn he b i a (fun e => hi (e ▸ ha)) x h)
      · left; exact ⟨Or.inr h, hU⟩
    · right; exact h
  · rintro (⟨hx | hx, h1⟩ | h)
    · by_cases hp : x ∈ prs b i
      · right; left; exact hp
      · left; exact ⟨hx, fun h => h.elim hp h1⟩
    · right; left; exact hx
    · right; right; exact h

lemma GU_insert (hn : 2 ≤ n) (he : Even n) (q : ℕ) (b : Bool) (F : Finset (Fin n) → ℝ)
    (U : Finset (Fin (n / 2))) (i : Fin (n / 2)) (hi : i ∉ U) (X : Finset (Fin n)) :
    GU q b F (insert i U) X = ∑ e : Bool, wtB q (cX b X i) e * GU q b F U (setPair b X i e) := by
  classical
  unfold GU
  rw [Finset.sum_powerset_insert hi, Fintype.sum_bool, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun S hS => ?_)
    have hSU := Finset.mem_powerset.1 hS
    have hiS : i ∉ S := fun h => hi (hSU h)
    rw [Finset.prod_insert hi, decide_eq_true (Finset.mem_insert_self i S), setS_insert_t hn he b X i U S hi]
    rw [mul_assoc]; congr 2
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [cX_setPair hn he b X i j hji]
    congr 1
    simp only [Finset.mem_insert, hji, false_or]
  · refine Finset.sum_congr rfl (fun S hS => ?_)
    have hSU := Finset.mem_powerset.1 hS
    have hiS : i ∉ S := fun h => hi (hSU h)
    rw [Finset.prod_insert hi, decide_eq_false hiS, setS_insert_f hn he b X i U S]
    rw [mul_assoc]; congr 2
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [cX_setPair hn he b X i j hji]

lemma wtB_nonneg (q : ℕ) (c : Bool × Bool) (e : Bool) : 0 ≤ wtB q c e := by
  unfold wtB ppB; split_ifs <;> positivity

lemma parity_flip (he : Even n) (hn : 2 ≤ n) (x : Fin n) :
    (x + 1).val % 2 ≠ x.val % 2 ∧ (x - 1).val % 2 ≠ x.val % 2 := by
  obtain ⟨K, hK⟩ := he
  have hx := x.isLt
  constructor
  · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [mod_two (n := n) (x.val + 1) (by omega)]; split_ifs <;> omega
  · rw [Fin.sub_def]; simp only
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [mod_two (n := n) _ (by omega)]; split_ifs <;> omega

open Classical in
def hU (b : Bool) (h h' : Fin n → ℝ) (U : Finset (Fin (n / 2))) (x : Fin n) : ℝ :=
  if x ∈ U.image (gateSnd n b) then h' x else h x

theorem GU_le (hn : 2 ≤ n) (he : Even n) (q : ℕ) (hq : 0 < q) (b : Bool) (h h' : Fin n → ℝ)
    (hh : ∀ x, 0 ≤ h x) (hh'0 : ∀ x, 0 ≤ h' x)
    (hβ : ∀ j, ppB q * h (gateSnd n b j + 1) + ppB q * h (gateSnd n b j - 1) ≤ h' (gateSnd n b j))
    (U : Finset (Fin (n / 2))) : ∀ X, GU q b (Psi q h) U X ≤ Psi q (hU b h h' U) X := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro X
    unfold GU setS hU
    simp
  | insert i U hi ih =>
    intro X
    rw [GU_insert hn he q b _ U i hi X]
    have hint : ∀ x, ¬ (x + 1 ∈ U.image (gateSnd n b) ∨ x - 1 ∈ U.image (gateSnd n b)) ∨
        x ∉ (insert i U).image (gateSnd n b) := by
      intro x
      by_cases hx : x ∈ (insert i U).image (gateSnd n b)
      · left
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
        rintro (h1 | h1) <;> obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 h1
        · have := (parity_flip he hn (gateSnd n b j)).1
          rw [← hj', snd_parity he, snd_parity he] at this; exact this rfl
        · have := (parity_flip he hn (gateSnd n b j)).2
          rw [← hj', snd_parity he, snd_parity he] at this; exact this rfl
      · right; exact hx
    calc ∑ e : Bool, wtB q (cX b X i) e * GU q b (Psi q h) U (setPair b X i e)
        ≤ ∑ e : Bool, wtB q (cX b X i) e * Psi q (hU b h h' U) (setPair b X i e) :=
          Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (ih _) (wtB_nonneg q _ e))
      _ ≤ Psi q (hU b h h' (insert i U)) X := by
          apply gate1 hn he q hq b i
          · intro x; unfold hU; split_ifs; exact hh'0 x; exact hh x
          · intro x hx
            unfold hU
            by_cases h1 : x ∈ U.image (gateSnd n b)
            · have h2 : x ∈ (insert i U).image (gateSnd n b) := by
                rw [Finset.image_insert]; exact Finset.mem_insert_of_mem h1
              rw [if_pos h1, if_pos h2]
            · have h2 : x ∉ (insert i U).image (gateSnd n b) := by
                rw [Finset.image_insert, Finset.mem_insert]; tauto
              rw [if_neg h1, if_neg h2]
          · have hi' : gateSnd n b i ∈ (insert i U).image (gateSnd n b) :=
              Finset.mem_image_of_mem _ (Finset.mem_insert_self i U)
            have hp := hint (gateSnd n b i)
            have h1 : gateSnd n b i + 1 ∉ U.image (gateSnd n b) := by tauto
            have h2 : gateSnd n b i - 1 ∉ U.image (gateSnd n b) := by tauto
            unfold hU
            rw [if_neg h1, if_neg h2, if_pos hi']
            exact hβ i

lemma fst_cover (he : Even n) (b : Bool) (x : Fin n) (hx : ¬ x.val % 2 = if b then 1 else 0) :
    ∃ j : Fin (n / 2), gateFst n b j = x := by
  obtain ⟨K, hK⟩ := he
  have hxv := x.isLt
  cases b
  · simp only [Bool.false_eq_true, if_false] at hx
    refine ⟨⟨x.val / 2, by omega⟩, Fin.ext ?_⟩
    rw [fst_val]; simp only [Bool.false_eq_true, if_false]; omega
  · simp only [if_true] at hx
    refine ⟨⟨x.val / 2, by omega⟩, Fin.ext ?_⟩
    rw [fst_val]; simp only [if_true]; omega

open Classical in
def Xe (b : Bool) (e : Fin (n / 2) → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun k => ∃ j, e j = true ∧ (gateFst n b j = k ∨ gateSnd n b j = k))

theorem layer_GU (hn : 2 ≤ n) (he : Even n) (q : ℕ) (b : Bool) (F : Finset (Fin n) → ℝ)
    (X : Finset (Fin n)) :
    ∑ e : Fin (n / 2) → Bool, (∏ j, wtB q (cX b X j) (e j)) * F (Xe b e) = GU q b F Finset.univ X := by
  classical
  unfold GU
  refine Finset.sum_bij' (fun e _ => Finset.univ.filter (fun j => e j = true))
    (fun S _ => fun k => decide (k ∈ S)) (fun e _ => by simp) (fun S _ => Finset.mem_univ _)
    (fun e _ => by funext k; simp) (fun S _ => by ext k; simp) (fun e _ => ?_)
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_); simp
  · congr 1
    ext k
    unfold Xe setS prs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    have hcov : ∃ a : Fin (n / 2), k = gateFst n b a ∨ k = gateSnd n b a := by
      by_cases hp : k.val % 2 = if b then 1 else 0
      · obtain ⟨j, hj⟩ := internal_cover hn he b k hp; exact ⟨j, Or.inr hj.symm⟩
      · obtain ⟨j, hj⟩ := fst_cover he b k hp; exact ⟨j, Or.inl hj.symm⟩
    constructor
    · rintro ⟨j, hj, h⟩; right; exact ⟨j, hj, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
    · rintro (⟨_, h⟩ | ⟨j, hj, h⟩)
      · exact absurd hcov h
      · exact ⟨j, hj, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

def par (t : ℕ) : Bool := decide (t % 2 = 0)

def Zt (q : ℕ) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | t + 1, X => ∑ e : Fin (n / 2) → Bool, (∏ j, wtB q (cX (par t) X j) (e j)) * Zt q t (Xe (par t) e)

def hfun (q t : ℕ) (x : Fin n) : ℝ := if x.val % 2 = t % 2 then (2 * ppB q) ^ t else (2 * ppB q) ^ (t - 1)

lemma hfun_nonneg (q t : ℕ) (x : Fin n) : 0 ≤ hfun q t x := by
  unfold hfun ppB; split_ifs <;> positivity

lemma Psi_ge_one (q t : ℕ) (X : Finset (Fin n)) (h : Fin n → ℝ) (hh : ∀ x, 0 ≤ h x)
    (h1 : ∀ x, h x = 1) : 1 ≤ Psi q h X := by
  classical
  have hmem : (∅ : Finset (Finset (Fin n))) ∈ RDs X := by
    rw [rds_mem]; constructor <;> simp
  unfold Psi
  have hterm : wD q (∅ : Finset (Finset (Fin n))) * ∏ w ∈ cuts X ∅, h w = 1 := by
    simp only [wD, Finset.prod_empty, one_mul, h1, Finset.prod_const_one]
  calc (1 : ℝ) = wD q (∅ : Finset (Finset (Fin n))) * ∏ w ∈ cuts X ∅, h w := hterm.symm
    _ ≤ _ := Finset.single_le_sum (f := fun D => wD q D * ∏ w ∈ cuts X D, h w)
        (fun D _ => mul_nonneg (wD_nonneg q D) (Finset.prod_nonneg (fun w _ => hh w))) hmem

theorem Zt_le_Psi (hn : 2 ≤ n) (he : Even n) (q : ℕ) (hq : 0 < q) :
    ∀ (t : ℕ) (X : Finset (Fin n)), Zt q t X ≤ Psi q (hfun q t) X := by
  classical
  intro t
  induction t with
  | zero =>
    intro X
    show (1 : ℝ) ≤ _
    exact Psi_ge_one q 0 X _ (hfun_nonneg q 0) (fun x => by unfold hfun; split_ifs <;> simp)
  | succ t ih =>
    intro X
    show ∑ e : Fin (n / 2) → Bool, (∏ j, wtB q (cX (par t) X j) (e j)) * Zt q t (Xe (par t) e) ≤ _
    calc _ ≤ ∑ e : Fin (n / 2) → Bool, (∏ j, wtB q (cX (par t) X j) (e j)) *
          Psi q (hfun q t) (Xe (par t) e) :=
          Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (ih _)
            (Finset.prod_nonneg (fun j _ => wtB_nonneg q _ _)))
      _ = GU q (par t) (Psi q (hfun q t)) Finset.univ X := layer_GU hn he q (par t) _ X
      _ ≤ Psi q (hU (par t) (hfun q t) (hfun q (t + 1)) Finset.univ) X := by
          apply GU_le hn he q hq (par t) _ _ (hfun_nonneg q t) (hfun_nonneg q (t + 1))
          intro j
          set β := gateSnd n (par t) j with hβdef
          have hp : β.val % 2 = if par t then 1 else 0 := snd_parity he (par t) j
          have hf1 : (β + 1).val % 2 ≠ β.val % 2 := (parity_flip he hn β).1
          have hf2 : (β - 1).val % 2 ≠ β.val % 2 := (parity_flip he hn β).2
          have hb : β.val % 2 = (t + 1) % 2 := by
            unfold par at hp; by_cases ht : t % 2 = 0
            · rw [if_pos (by simp [ht])] at hp; omega
            · rw [if_neg (by simp [ht])] at hp; omega
          have e1 : (β + 1).val % 2 = t % 2 := by omega
          have e2 : (β - 1).val % 2 = t % 2 := by omega
          unfold hfun
          rw [if_pos e1, if_pos e2, if_pos hb, pow_succ]
          linarith
      _ = Psi q (hfun q (t + 1)) X := by
          congr 1
          funext x
          unfold hU
          by_cases hx : x ∈ Finset.univ.image (gateSnd n (par t))
          · rw [if_pos hx]
          · rw [if_neg hx]
            have hnp : ¬ x.val % 2 = if par t then 1 else 0 := by
              intro hp
              obtain ⟨j, hj⟩ := internal_cover hn he (par t) x hp
              exact hx (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
            have hx2 : x.val % 2 = t % 2 := by
              unfold par at hnp; by_cases ht : t % 2 = 0
              · rw [if_pos (by simp [ht])] at hnp; omega
              · rw [if_neg (by simp [ht])] at hnp; omega
            have hx3 : ¬ x.val % 2 = (t + 1) % 2 := by omega
            unfold hfun
            rw [if_pos hx2, if_neg hx3]; simp

end LayerB

theorem Zt_XA {m : ℕ} (ℓ : Fin (2 * m) → ℕ) (hn : 2 ≤ n) (he : Even n) (hm : 1 ≤ m)
    (hsum : ∑ k, ℓ k = n) (hℓ : ∀ k, 1 ≤ ℓ k) (r : Fin n) (q : ℕ) (hq : 2 ≤ q) (t : ℕ) :
    Zt q t (DisjointSubsys.altSubsystem ℓ r) ≤
      ∑ k ∈ Finset.range (m + 1), DisjointSubsys.vartheta q m ℓ (2 * k) *
        DisjointSubsys.alpha q t ^ (2 * k) := by
  have h2p : 0 ≤ 2 * ppB q := by unfold ppB; positivity
  have h2p1 : 2 * ppB q ≤ 1 := by
    unfold ppB
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith [sq_nonneg ((q : ℝ) - 1)]
  have hal : DisjointSubsys.alpha q t = (2 * ppB q) ^ (t - 1) := by
    unfold DisjointSubsys.alpha ppB; rw [mul_div_assoc]
  refine (Zt_le_Psi hn he q (by omega) t _).trans ?_
  rw [hal]
  apply Psi_XA_le ℓ hn hm hsum hℓ r q (hfun q t) _ (pow_nonneg h2p _) (hfun_nonneg q t)
  intro x
  unfold hfun
  split_ifs
  · rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp
    · rw [show t = (t - 1) + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      exact mul_le_of_le_one_right (pow_nonneg h2p _) h2p1
  · exact le_rfl

end RB



noncomputable section

namespace G2
open DisjointSubsys MeasureTheory
open scoped ComplexConjugate

variable {q n : ℕ}

def sw (X : Finset (Fin n)) (a b : Config q n) : Config q n := fun k => if k ∈ X then b k else a k

def Pc (X : Finset (Fin n)) (ψ : Config q n → ℂ) : ℂ :=
  ∑ a, ∑ b, ψ a * ψ b * conj (ψ (sw X a b)) * conj (ψ (sw X b a))

lemma sw_invol (X : Finset (Fin n)) (a b : Config q n) :
    sw X (sw X a b) (sw X b a) = a ∧ sw X (sw X b a) (sw X a b) = b := by
  constructor <;> funext k <;> unfold sw <;> by_cases hk : k ∈ X <;> simp [hk]

def swPerm (X : Finset (Fin n)) : Equiv.Perm (Config q n × Config q n) :=
  Function.Involutive.toPerm (fun p => (sw X p.1 p.2, sw X p.2 p.1))
    (fun p => by
      obtain ⟨a, b⟩ := p
      simp only [(sw_invol X a b).1, (sw_invol X a b).2])

theorem Pc_re_le_one (X : Finset (Fin n)) (ψ : Config q n → ℂ) (hψ : IsUnitVec ψ) :
    (Pc X ψ).re ≤ 1 := by
  have hS : ∑ a : Config q n, ∑ b : Config q n, ‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 = 1 := by
    rw [← Finset.sum_mul_sum]; unfold IsUnitVec at hψ; rw [hψ, one_mul]
  have hS' : ∑ a : Config q n, ∑ b : Config q n,
      ‖ψ (sw X a b)‖ ^ 2 * ‖ψ (sw X b a)‖ ^ 2 = 1 := by
    rw [← hS]
    simp only [← Fintype.sum_prod_type']
    exact Equiv.sum_comp (swPerm X) (fun p => ‖ψ p.1‖ ^ 2 * ‖ψ p.2‖ ^ 2)
  have hnorm : ‖Pc X ψ‖ ≤ ∑ a : Config q n, ∑ b : Config q n,
      (‖ψ a‖ * ‖ψ b‖) * (‖ψ (sw X a b)‖ * ‖ψ (sw X b a)‖) := by
    unfold Pc
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
    simp only [norm_mul, Complex.norm_conj]
    exact le_of_eq (by ring)
  have hamgm : ∀ a b : Config q n, (‖ψ a‖ * ‖ψ b‖) * (‖ψ (sw X a b)‖ * ‖ψ (sw X b a)‖) ≤
      (‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 + ‖ψ (sw X a b)‖ ^ 2 * ‖ψ (sw X b a)‖ ^ 2) / 2 := by
    intro a b
    nlinarith [sq_nonneg (‖ψ a‖ * ‖ψ b‖ - ‖ψ (sw X a b)‖ * ‖ψ (sw X b a)‖)]
  have h2 : ∑ a : Config q n, ∑ b : Config q n,
      (‖ψ a‖ * ‖ψ b‖) * (‖ψ (sw X a b)‖ * ‖ψ (sw X b a)‖) ≤ 1 := by
    calc _ ≤ ∑ a : Config q n, ∑ b : Config q n,
          (‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 + ‖ψ (sw X a b)‖ ^ 2 * ‖ψ (sw X b a)‖ ^ 2) / 2 :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hamgm a b))
      _ = 1 := by
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hS, hS']
          norm_num
  exact (Complex.re_le_norm _).trans (hnorm.trans h2)

/-- splitting a configuration into its parts on `A` and off `A` -/
def splitE (A : Finset (Fin n)) : (A → Fin q) × ({k : Fin n // k ∉ A} → Fin q) ≃ Config q n :=
  (Equiv.piEquivPiSubtypeProd (fun k => k ∈ A) (fun _ => Fin q)).symm

lemma splitE_eq (A : Finset (Fin n)) (x : A → Fin q) (z : {k : Fin n // k ∉ A} → Fin q) :
    splitE A (x, z) = merge A x z := rfl

lemma sw_merge (A : Finset (Fin n)) (x y : A → Fin q) (z w : {k : Fin n // k ∉ A} → Fin q) :
    sw A (merge A x z) (merge A y w) = merge A y z := by
  funext k; unfold sw merge; by_cases hk : k ∈ A <;> simp [hk]

lemma sum_split (A : Finset (Fin n)) (f : Config q n → ℂ) :
    ∑ a, f a = ∑ x : A → Fin q, ∑ z : {k : Fin n // k ∉ A} → Fin q, f (merge A x z) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (splitE A) _ _ (fun p => rfl)).symm

theorem purity_eq (A : Finset (Fin n)) (ψ : Config q n → ℂ) :
    purity (reducedState A ψ) = (Pc A ψ).re := by
  unfold purity
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, reducedState]
  unfold Pc
  rw [sum_split A]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp_rw [sum_split A (fun b => _ * ψ b * _ * _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun w _ => ?_))
  rw [sw_merge, sw_merge]
  ring

end G2


namespace G3
open DisjointSubsys MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped ComplexConjugate

variable {q n : ℕ} [NeZero n]

def peF (b : Bool) (x : Config q n) : Fin (n / 2) → Fin q × Fin q :=
  fun j => (x (gateFst n b j), x (gateSnd n b j))

lemma peF_inj (hn : 2 ≤ n) (he : Even n) (b : Bool) : Function.Injective (peF (q := q) (n := n) b) := by
  intro x y hxy
  funext k
  by_cases hp : k.val % 2 = if b then 1 else 0
  · obtain ⟨j, hj⟩ := RB.internal_cover hn he b k hp
    have := congrArg (fun f => (f j).2) hxy
    simp only [peF] at this; rw [hj] at this; exact this
  · obtain ⟨j, hj⟩ := RB.fst_cover he b k hp
    have := congrArg (fun f => (f j).1) hxy
    simp only [peF] at this; rw [hj] at this; exact this

def pe (hn : 2 ≤ n) (he : Even n) (b : Bool) : Config q n ≃ (Fin (n / 2) → Fin q × Fin q) :=
  Equiv.ofBijective (peF b) ((Fintype.bijective_iff_injective_and_card _).2 ⟨peF_inj hn he b, by
    obtain ⟨K, hK⟩ := he
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    rw [show n / 2 = K by omega, hK, ← pow_two, ← pow_mul]; ring_nf⟩)

lemma pe_apply (hn : 2 ≤ n) (he : Even n) (b : Bool) (x : Config q n) : pe hn he b x = peF b x := rfl

lemma swp_peF (b : Bool) (X : Finset (Fin n)) (a c : Config q n) :
    L2W.swp (RB.cX b X) (peF b a) (peF b c) = peF b (G2.sw X a c) := by
  funext j
  simp only [L2W.swp, L2W.swpair, RB.cX, peF, G2.sw, decide_eq_true_eq]
  try (split_ifs <;> rfl)

lemma Pc_eq_Pt (hn : 2 ≤ n) (he : Even n) (b : Bool) (X : Finset (Fin n)) (ψ : Config q n → ℂ) :
    G2.Pc X ψ = L2W.Pt (RB.cX b X) (ψ ∘ (pe hn he b).symm) := by
  unfold G2.Pc L2W.Pt
  rw [← (pe hn he b).sum_comp]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← (pe hn he b).sum_comp]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have k : ∀ y : Config q n, (pe hn he b).symm (peF b y) = y := fun y => (pe hn he b).symm_apply_apply y
  simp only [Function.comp, Equiv.symm_apply_apply, pe_apply, swp_peF, k]

lemma mulVec_pe (hn : 2 ≤ n) (he : Even n) (b : Bool) (G : Fin (n / 2) → Gate q)
    (ψ : Config q n → ℂ) :
    (layerMatrix b G *ᵥ ψ) ∘ (pe hn he b).symm = L2W.tens G (ψ ∘ (pe hn he b).symm) := by
  funext x
  simp only [Function.comp, Matrix.mulVec, dotProduct, L2W.tens]
  rw [← (pe hn he b).symm.sum_comp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  unfold layerMatrix
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have h1 : peF b ((pe hn he b).symm x) = x := by
    rw [← pe_apply hn he b, Equiv.apply_symm_apply]
  have h2 : peF b ((pe hn he b).symm y) = y := by
    rw [← pe_apply hn he b, Equiv.apply_symm_apply]
  have e1 := congrFun h1 j
  have e2 := congrFun h2 j
  simp only [peF] at e1 e2
  rw [e1, e2]

lemma cX_Xe (hn : 2 ≤ n) (he : Even n) (b : Bool) (e : Fin (n / 2) → Bool) :
    RB.cX b (RB.Xe b e) = fun j => (e j, e j) := by
  funext j
  unfold RB.cX RB.Xe
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · by_cases hj : e j = true
    · simp only [hj, decide_eq_true_eq]; exact ⟨j, hj, Or.inl rfl⟩
    · simp only [Bool.not_eq_true] at hj
      simp only [hj, decide_eq_false_iff_not, not_exists, not_and]
      intro j' hj' hor
      by_cases hjj : j' = j
      · subst hjj; simp_all
      · have := RB.pair_disj hn he b j' j hjj; tauto
  · by_cases hj : e j = true
    · simp only [hj, decide_eq_true_eq]; exact ⟨j, hj, Or.inr rfl⟩
    · simp only [Bool.not_eq_true] at hj
      simp only [hj, decide_eq_false_iff_not, not_exists, not_and]
      intro j' hj' hor
      by_cases hjj : j' = j
      · subst hjj; simp_all
      · have := RB.pair_disj hn he b j' j hjj; tauto

theorem layer_step (hn : 2 ≤ n) (he : Even n) (hq : 2 ≤ q) (b : Bool) (X : Finset (Fin n))
    (ψ : Config q n → ℂ) :
    ∫ G, G2.Pc X (layerMatrix b G *ᵥ ψ) ∂(Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q)) =
      ∑ e : Fin (n / 2) → Bool, ((∏ j, RB.wtB q (RB.cX b X j) (e j) : ℝ) : ℂ) *
        G2.Pc (RB.Xe b e) ψ := by
  have h1 : ∀ G : Fin (n / 2) → Gate q, G2.Pc X (layerMatrix b G *ᵥ ψ) =
      L2W.Pt (RB.cX b X) (L2W.tens G (ψ ∘ (pe hn he b).symm)) := by
    intro G; rw [Pc_eq_Pt hn he b, mulVec_pe]
  simp_rw [h1]
  rw [L2W.layer_avg hq]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Pc_eq_Pt hn he b (RB.Xe b e), cX_Xe hn he b e]
  rfl

end G3


namespace G4
open DisjointSubsys MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped ComplexConjugate

variable {q n : ℕ}

lemma brickwork_succ (t : ℕ) (g : Fin (t + 1) → Fin (n / 2) → Gate q) :
    brickwork g = layerMatrix (decide (t % 2 = 0)) (g (Fin.last t)) *
      brickwork (fun s : Fin t => g s.castSucc) := by
  unfold brickwork
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp

lemma brickwork_zero (g : Fin 0 → Fin (n / 2) → Gate q) : brickwork g = 1 := by
  unfold brickwork; simp

lemma layer_cont (b : Bool) : Continuous (fun G : Fin (n / 2) → Gate q => layerMatrix b G) := by
  refine continuous_pi (fun x => continuous_pi (fun y => ?_))
  unfold layerMatrix
  have hV : ∀ i k : Fin q × Fin q, Continuous fun V : Gate q =>
      (V : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) i k := fun i k =>
    (continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val)
  refine continuous_finsetProd _ (fun j _ => ?_)
  exact (hV _ _).comp (continuous_apply j)

lemma brickwork_cont : ∀ t : ℕ, Continuous (fun g : Fin t → Fin (n / 2) → Gate q => brickwork g) := by
  intro t
  induction t with
  | zero => simp only [brickwork_zero]; exact continuous_const
  | succ t ih =>
    have : (fun g : Fin (t + 1) → Fin (n / 2) → Gate q => brickwork g) = fun g =>
        layerMatrix (decide (t % 2 = 0)) (g (Fin.last t)) * brickwork (fun s : Fin t => g s.castSucc) := by
      funext g; exact brickwork_succ t g
    rw [this]
    exact ((layer_cont _).comp (continuous_apply _)).matrix_mul
      (ih.comp (continuous_pi (fun s => continuous_apply _)))

lemma Pc_cont (X : Finset (Fin n)) : Continuous (fun ψ : Config q n → ℂ => G2.Pc X ψ) := by
  unfold G2.Pc
  refine continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ => ?_))
  exact (((continuous_apply a).mul (continuous_apply b)).mul
    (Complex.continuous_conj.comp (continuous_apply _))).mul
    (Complex.continuous_conj.comp (continuous_apply _))

lemma F_cont (t : ℕ) (X : Finset (Fin n)) (φ : Config q n → ℂ) :
    Continuous (fun g : Fin t → Fin (n / 2) → Gate q => G2.Pc X (brickwork g *ᵥ φ)) :=
  (Pc_cont X).comp ((brickwork_cont t).matrix_mulVec continuous_const)

lemma int_cont {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma int_cont_re {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end G4


namespace G5
open DisjointSubsys MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped ComplexConjugate

variable {q n : ℕ}

abbrev Lay (q n : ℕ) := Fin (n / 2) → Gate q

instance gateLaw_prob (q n t : ℕ) : IsProbabilityMeasure (gateLaw q n t) := by
  unfold gateLaw; infer_instance

theorem integral_split (t : ℕ) (F : (Fin (t + 1) → Lay q n) → ℝ) (hF : Continuous F) :
    ∫ g, F g ∂gateLaw q n (t + 1) =
      ∫ rest, ∫ G, F (Fin.snoc rest G) ∂(Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q))
        ∂(gateLaw q n t) := by
  set ν : Measure (Lay q n) := Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => ν) (Fin.last t)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => Lay q n) (Fin.last t)
  have hsymm : ∀ p : Lay q n × (Fin t → Lay q n), e.symm p = Fin.snoc p.2 p.1 := by
    intro p
    change @Fin.insertNth t (fun _ => Lay q n) (Fin.last t) p.1 p.2 = Fin.snoc p.2 p.1
    exact Fin.insertNth_last' p.1 p.2
  have h1 := hmp.integral_comp' (fun p => F (e.symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  unfold gateLaw
  rw [h1]
  have hcont : Continuous fun p : Lay q n × (Fin t → Lay q n) => F (e.symm p) := by
    simp only [hsymm]
    exact hF.comp (Continuous.finSnoc continuous_snd continuous_fst)
  rw [integral_prod_symm _ (G4.int_cont_re _ hcont)]
  simp only [hsymm]
  rfl

theorem main_ind (hn : 2 ≤ n) (he : Even n) (hq : 2 ≤ q) [NeZero n] (φ : Config q n → ℂ)
    (hφ : IsUnitVec φ) : ∀ (t : ℕ) (X : Finset (Fin n)),
      ∫ g, (G2.Pc X (brickwork g *ᵥ φ)).re ∂gateLaw q n t ≤ RB.Zt q t X := by
  intro t
  induction t with
  | zero =>
    intro X
    simp only [G4.brickwork_zero, Matrix.one_mulVec, integral_const, probReal_univ, one_smul]
    show (G2.Pc X φ).re ≤ 1
    exact G2.Pc_re_le_one X φ hφ
  | succ t ih =>
    intro X
    rw [integral_split t (fun g => (G2.Pc X (brickwork g *ᵥ φ)).re)
      ((Complex.continuous_re).comp (G4.F_cont (t + 1) X φ))]
    have hin : ∀ rest : Fin t → Lay q n,
        ∫ G, (G2.Pc X (brickwork (Fin.snoc rest G : Fin (t + 1) → Lay q n) *ᵥ φ)).re
          ∂(Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q)) =
        ∑ e : Fin (n / 2) → Bool, (∏ j, RB.wtB q (RB.cX (RB.par t) X j) (e j)) *
          (G2.Pc (RB.Xe (RB.par t) e) (brickwork rest *ᵥ φ)).re := by
      intro rest
      have hb : ∀ G : Lay q n, brickwork (Fin.snoc rest G : Fin (t + 1) → Lay q n) *ᵥ φ =
          layerMatrix (RB.par t) G *ᵥ (brickwork rest *ᵥ φ) := by
        intro G
        rw [G4.brickwork_succ, Matrix.mulVec_mulVec]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rfl
      simp only [hb]
      have hint : Integrable (fun G : Lay q n => G2.Pc X (layerMatrix (RB.par t) G *ᵥ (brickwork rest *ᵥ φ)))
          (Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q)) :=
        G4.int_cont _ ((G4.Pc_cont X).comp ((G4.layer_cont _).matrix_mulVec continuous_const))
      have := integral_re hint
      simp only [RCLike.re_to_complex] at this
      rw [this, G3.layer_step hn he hq (RB.par t) X]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Complex.re_ofReal_mul]
    simp only [hin]
    rw [integral_finsetSum]
    · show ∑ e, _ ≤ ∑ e : Fin (n / 2) → Bool, (∏ j, RB.wtB q (RB.cX (RB.par t) X j) (e j)) *
          RB.Zt q t (RB.Xe (RB.par t) e)
      refine Finset.sum_le_sum (fun e _ => ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ih _) (Finset.prod_nonneg (fun j _ => RB.wtB_nonneg q _ _))
    · intro e _
      exact (G4.int_cont_re _ ((Complex.continuous_re).comp (G4.F_cont t _ φ))).const_mul _

end G5

theorem solution (q n m t : ℕ) (hq : 2 ≤ q) (hn : Even n) (hm : 1 ≤ m)
    (ℓ : Fin (2 * m) → ℕ) (hℓ : ∀ k, 1 ≤ ℓ k) (hsum : ∑ k, ℓ k = n) (r : Fin n)
    (ht : 1 ≤ t) (φ : DisjointSubsys.Config q n → ℂ) (hφ : DisjointSubsys.IsUnitVec φ) :
    ∫ g, DisjointSubsys.purity (DisjointSubsys.rhoA (DisjointSubsys.altSubsystem ℓ r)
        (DisjointSubsys.brickwork g) φ) ∂DisjointSubsys.gateLaw q n t ≤
      ∑ k ∈ Finset.range (m + 1), DisjointSubsys.vartheta q m ℓ (2 * k) *
        DisjointSubsys.alpha q t ^ (2 * k) := by
  have hn2 : 2 ≤ n := by
    have h1 : ∑ k : Fin (2 * m), (1 : ℕ) ≤ ∑ k, ℓ k := Finset.sum_le_sum (fun k _ => hℓ k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  haveI : NeZero n := ⟨by omega⟩
  have e1 : ∀ g : Fin t → Fin (n / 2) → DisjointSubsys.Gate q, DisjointSubsys.purity (DisjointSubsys.rhoA (DisjointSubsys.altSubsystem ℓ r)
      (DisjointSubsys.brickwork g) φ) =
      (G2.Pc (DisjointSubsys.altSubsystem ℓ r) (DisjointSubsys.brickwork g *ᵥ φ)).re := by
    intro g; exact G2.purity_eq _ _
  simp only [e1]
  exact (G5.main_ind hn2 hn hq φ hφ t _).trans (RB.Zt_XA ℓ hn2 hn hm hsum hℓ r q hq t)
