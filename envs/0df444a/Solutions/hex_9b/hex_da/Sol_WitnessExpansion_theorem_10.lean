-- Prove2me | solution 1 for WitnessExpansion.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:18:40.570748+00:00
-- url     : https://prove2.me/submissions/605fe64a-ff72-455e-8f0b-4bcaa47a05fc

import Mathlib
import Definitions.hex_9c.hex_1d.Def_WitnessExpansion_Entanglement
import Theorems.hex_0e.hex_15.Thm_WitnessExpansion_lemma_1
import Theorems.hex_2c.hex_65.Thm_WitnessExpansion_lemma_3
import Theorems.hex_22.hex_e9.Thm_WitnessExpansion_observation_1
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

open WitnessExpansion

namespace T3

variable {d : ℕ}

lemma kron_mem (UA UB : unitaryGroup (Fin d) ℂ) :
    (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Bip d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp UA.2, Matrix.mem_unitaryGroup_iff.mp UB.2, one_kronecker_one]

/-- The product unitaries as a subgroup. -/
def prodSub (d : ℕ) : Subgroup (unitaryGroup (Bip d) ℂ) where
  carrier := {U | ∃ UA UB : unitaryGroup (Fin d) ℂ,
    (U : Matrix (Bip d) (Bip d) ℂ) = (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ)}
  mul_mem' := by
    rintro U V ⟨UA, UB, hU⟩ ⟨VA, VB, hV⟩
    refine ⟨UA * VA, UB * VB, ?_⟩
    show (U : Matrix (Bip d) (Bip d) ℂ) * (V : Matrix (Bip d) (Bip d) ℂ) = _
    rw [hU, hV, ← mul_kronecker_mul]
    rfl
  one_mem' := ⟨1, 1, by
    show (1 : Matrix (Bip d) (Bip d) ℂ) = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)
    rw [one_kronecker_one]⟩
  inv_mem' := by
    rintro U ⟨UA, UB, hU⟩
    refine ⟨UA⁻¹, UB⁻¹, ?_⟩
    show star (U : Matrix (Bip d) (Bip d) ℂ) = star (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (UB : Matrix (Fin d) (Fin d) ℂ)
    rw [hU, Matrix.star_eq_conjTranspose, conjTranspose_kronecker]
    rfl

lemma local_eq : localUnitaries d = prodSub d := by
  apply le_antisymm
  · rw [localUnitaries, Subgroup.closure_le]
    intro U hU
    exact hU
  · intro U hU
    exact Subgroup.subset_closure hU

lemma cont_kron : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
    (p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) := by
  have c1 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_fst
  have c2 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ)) := continuous_subtype_val.comp continuous_snd
  refine continuous_pi (fun a => continuous_pi (fun b => ?_))
  simp only [kroneckerMap_apply]
  have h1 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.1 : Matrix (Fin d) (Fin d) ℂ) a.1 b.1) :=
    (continuous_apply b.1).comp ((continuous_apply a.1).comp c1)
  have h2 : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (p.2 : Matrix (Fin d) (Fin d) ℂ) a.2 b.2) :=
    (continuous_apply b.2).comp ((continuous_apply a.2).comp c2)
  exact h1.mul h2

lemma local_closed : IsClosed (localUnitaries d : Set (unitaryGroup (Bip d) ℂ)) := by
  rw [local_eq]
  have hc : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (⟨(p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ), kron_mem p.1 p.2⟩ :
        unitaryGroup (Bip d) ℂ)) := cont_kron.subtype_mk _
  have : ((prodSub d : Subgroup (unitaryGroup (Bip d) ℂ)) : Set (unitaryGroup (Bip d) ℂ)) =
      Set.range (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (⟨(p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ), kron_mem p.1 p.2⟩ :
        unitaryGroup (Bip d) ℂ)) := by
    ext U
    constructor
    · rintro ⟨UA, UB, hU⟩
      exact ⟨(UA, UB), Subtype.ext hU.symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  rw [this]
  exact (isCompact_range hc).isClosed

/-- `Tr(S X) = Σ_{i,μ} X_{(μ,i),(i,μ)}`. -/
lemma trace_swap (X : Matrix (Bip d) (Bip d) ℂ) :
    (swapOp d * X).trace = ∑ i : Fin d, ∑ μ : Fin d, X (μ, i) (i, μ) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => ?_))
  rw [Finset.sum_eq_single (μ, i)]
  · simp [swapOp]
  · intro b _ hb
    simp only [swapOp]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hb
    exact Prod.ext h2.symm h1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma maxEnt_mulVec (VA VB : Matrix (Fin d) (Fin d) ℂ) (i μ : Fin d) :
    ((VA ⊗ₖ VB) *ᵥ maxEntVec d) (i, μ) = ((Real.sqrt d)⁻¹ : ℂ) * ∑ t, VA i t * VB μ t := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, maxEntVec, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single t]
  · simp only [if_true]
    ring
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_eq_sum (M ρ : Matrix (Bip d) (Bip d) ℂ) :
    (M * ρ).trace = ∑ x, ∑ y, M y x * ρ x y := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- The involution `((a₁,a₂),(b₁,b₂)) ↦ ((a₁,b₂),(b₁,a₂))`. -/
def swapE (d : ℕ) : (Bip d × Bip d) ≃ (Bip d × Bip d) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv p := by simp
  right_inv p := by simp

lemma expect_eq_sum (ρ : Matrix (Bip d) (Bip d) ℂ) (Φ : Bip d → ℂ) :
    expect (partialTransposeB ρ) Φ =
      ∑ x, ∑ y, star (Φ (x.1, y.2)) * Φ (y.1, x.2) * ρ x y := by
  unfold expect partialTransposeB
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  exact Fintype.sum_equiv (swapE d) _ _ (fun p => by simp only [swapE, Equiv.coe_fn_mk]; ring)

lemma swap_entry (W : Matrix (Bip d) (Bip d) ℂ) (a b : Bip d) :
    (Wᴴ * swapOp d * W) a b = ∑ y : Bip d, star (W (y.2, y.1) a) * W y b := by
  simp only [Matrix.mul_apply, conjTranspose_apply, swapOp]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_eq_single (y.2, y.1)]
  · simp
  · intro x _ hx
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    exact hx (Prod.ext h1 h2)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma key (UA UB : Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Bip d) (Bip d) ℂ) :
    ((UA ⊗ₖ UB)ᴴ * swapOp d * (UA ⊗ₖ UB) * ρ).trace =
      (d : ℂ) * expect (partialTransposeB ρ) ((UAᴴ ⊗ₖ UBᵀ) *ᵥ maxEntVec d) := by
  rw [trace_eq_sum, expect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hd : 0 < d := Fin.pos x.1
  rw [swap_entry, maxEnt_mulVec, maxEnt_mulVec]
  set c : ℂ := ((Real.sqrt d)⁻¹ : ℂ) with hc
  have hs : c * c * (d : ℂ) = 1 := by
    rw [hc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    simp [hd.ne']
  have hst : star c = c := by
    rw [hc, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  simp only [star_mul', hst, star_sum, conjTranspose_apply, transpose_apply, kroneckerMap_apply,
    star_star]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun μ _ => ?_))
  simp only [Complex.star_def]
  linear_combination (-((starRingEnd ℂ) (UA μ y.1) * (starRingEnd ℂ) (UB i y.2) * UA i x.1 * UB μ x.2 *
    ρ x y)) * hs

lemma wexp_kron (UA UB : unitaryGroup (Fin d) ℂ) (U : unitaryGroup (Bip d) ℂ)
    (hU : (U : Matrix (Bip d) (Bip d) ℂ) = (UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ))
    (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) :
    wexp (swapStd d) U ρ = 1 - (d : ℝ) * (expect (partialTransposeB ρ)
      (((UA : Matrix (Fin d) (Fin d) ℂ)ᴴ ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ)ᵀ) *ᵥ maxEntVec d)).re := by
  unfold wexp swapStd
  have hUU : star (U : Matrix (Bip d) (Bip d) ℂ) * (U : Matrix (Bip d) (Bip d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, hUU, Matrix.one_mul,
    Matrix.trace_sub, hρ, Matrix.star_eq_conjTranspose, hU, key, Complex.sub_re, Complex.one_re]
  simp [Complex.mul_re]

/-- The value set `{Re⟨Φ|ρ^{T_B}|Φ⟩ : Φ ∈ ME_d}`. -/
def Xset (ρ : Matrix (Bip d) (Bip d) ℂ) : Set ℝ :=
  {x : ℝ | ∃ Φ ∈ maxEntOrbit d, x = (expect (partialTransposeB ρ) Φ).re}

lemma val_mem (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) (U : unitaryGroup (Bip d) ℂ)
    (hU : U ∈ localUnitaries d) : ∃ x ∈ Xset ρ, wexp (swapStd d) U ρ = 1 - (d : ℝ) * x := by
  rw [local_eq] at hU
  obtain ⟨UA, UB, hU⟩ := hU
  refine ⟨_, ⟨_, ⟨⟨star (UA : Matrix (Fin d) (Fin d) ℂ), Unitary.star_mem UA.2⟩,
    ⟨(UB : Matrix (Fin d) (Fin d) ℂ)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr UB.2⟩, rfl⟩, rfl⟩,
    wexp_kron UA UB U hU ρ hρ⟩

lemma val_attain (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.trace = 1) (x : ℝ) (hx : x ∈ Xset ρ) :
    ∃ U ∈ localUnitaries d, wexp (swapStd d) U ρ = 1 - (d : ℝ) * x := by
  obtain ⟨Φ, ⟨VA, VB, rfl⟩, rfl⟩ := hx
  set UA : unitaryGroup (Fin d) ℂ := ⟨star (VA : Matrix (Fin d) (Fin d) ℂ), Unitary.star_mem VA.2⟩
  set UB : unitaryGroup (Fin d) ℂ :=
    ⟨(VB : Matrix (Fin d) (Fin d) ℂ)ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr VB.2⟩
  refine ⟨⟨(UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ), kron_mem UA UB⟩,
    Subgroup.subset_closure ⟨UA, UB, rfl⟩, ?_⟩
  rw [wexp_kron UA UB _ rfl ρ hρ]
  congr 4
  simp [UA, UB, Matrix.star_eq_conjTranspose]

lemma cont_g (ρ : Matrix (Bip d) (Bip d) ℂ) :
    Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (expect (partialTransposeB ρ) (((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
        maxEntVec d)).re) := by
  have hv : Continuous (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      ((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ maxEntVec d) :=
    cont_kron.matrix_mulVec continuous_const
  unfold expect
  exact Complex.continuous_re.comp (hv.star.dotProduct (continuous_const.matrix_mulVec hv))

lemma exists_least (ρ : Matrix (Bip d) (Bip d) ℂ) : ∃ m, IsLeast (Xset ρ) m := by
  have hrange : Xset ρ = Set.range (fun p : unitaryGroup (Fin d) ℂ × unitaryGroup (Fin d) ℂ =>
      (expect (partialTransposeB ρ) (((p.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (p.2 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
        maxEntVec d)).re) := by
    ext x
    constructor
    · rintro ⟨Φ, ⟨VA, VB, rfl⟩, rfl⟩
      exact ⟨(VA, VB), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, p.2, rfl⟩, rfl⟩
  rw [hrange]
  exact (isCompact_range (cont_g ρ)).exists_isLeast (Set.range_nonempty _)

lemma haar_prob (G : Subgroup (unitaryGroup (Bip d) ℂ)) : IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

lemma haar_null (G : Subgroup (unitaryGroup (Bip d) ℂ)) (hG : IsClosed (G : Set (unitaryGroup (Bip d) ℂ))) :
    haarProb G (G : Set (unitaryGroup (Bip d) ℂ))ᶜ = 0 := by
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe hG.measurableSet.compl]
  have : (Subtype.val ⁻¹' ((G : Set (unitaryGroup (Bip d) ℂ))ᶜ) : Set G.topologicalClosure) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    have hx : (x : unitaryGroup (Bip d) ℂ) ∈ (G.topologicalClosure : Set (unitaryGroup (Bip d) ℂ)) := x.2
    rwa [Subgroup.topologicalClosure_coe, hG.closure_eq] at hx
  rw [this, measure_empty]

lemma swap_herm : (swapOp d)ᴴ = swapOp d := by
  ext a b
  simp only [conjTranspose_apply, swapOp]
  by_cases h : b.1 = a.2 ∧ b.2 = a.1
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩]; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]; simp

lemma swap_sq : swapOp d * swapOp d = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a.2, a.1)]
  · simp only [swapOp, Matrix.one_apply, true_and, if_true, one_mul]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext h2 h1)
  · intro c _ hc
    simp only [swapOp]
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hc (Prod.ext h2.symm h1.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapStd_psd : (swapStd d).PosSemidef := by
  have h : swapStd d = ((1 / 2 : ℝ) : ℂ) • ((1 - swapOp d)ᴴ * (1 - swapOp d)) := by
    rw [conjTranspose_sub, conjTranspose_one, swap_herm, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swap_sq, swapStd]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]
  exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by norm_num))

open scoped MatrixOrder in
lemma trace_nonneg_of_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (A X : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (A * X).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h := (hA.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp h).1

lemma wexp_nonneg (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : ρ.PosSemidef) (U : unitaryGroup (Bip d) ℂ) :
    0 ≤ wexp (swapStd d) U ρ := by
  unfold wexp
  have h : (star (U : Matrix (Bip d) (Bip d) ℂ) * swapStd d * (U : Matrix (Bip d) (Bip d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]
    exact swapStd_psd.conjTranspose_mul_mul_same _
  exact trace_nonneg_of_psd _ _ h hρ

lemma wexp_cont (ρ : Matrix (Bip d) (Bip d) ℂ) :
    Continuous (fun U : unitaryGroup (Bip d) ℂ => wexp (swapStd d) U ρ) := by
  unfold wexp
  have hU : Continuous (fun U : unitaryGroup (Bip d) ℂ => (U : Matrix (Bip d) (Bip d) ℂ)) :=
    continuous_subtype_val
  exact Complex.continuous_re.comp ((((hU.star.matrix_mul continuous_const).matrix_mul hU).matrix_mul
    continuous_const).matrix_trace)

lemma integrable_pow (G : Subgroup (unitaryGroup (Bip d) ℂ)) (ρ : Matrix (Bip d) (Bip d) ℂ) (α : ℕ) :
    Integrable (fun U => (wexp (swapStd d) U ρ) ^ α) (haarProb G) := by
  have := haar_prob G
  have hc : Continuous (fun U : unitaryGroup (Bip d) ℂ => (wexp (swapStd d) U ρ) ^ α) :=
    (wexp_cont ρ).pow α
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact Integrable.of_bound hc.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

lemma tendsto_root (c : ℝ) (hc : 0 < c) :
    Tendsto (fun α : ℕ => c ^ ((α : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun α : ℕ => ((α : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcont : Continuous (fun y : ℝ => c ^ y) := by
    have : (fun y : ℝ => c ^ y) = fun y => Real.exp (Real.log c * y) := by
      funext y; rw [Real.rpow_def_of_pos hc]
    rw [this]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have := (hcont.tendsto 0).comp h0
  rw [Real.rpow_zero] at this
  exact this

lemma lim_norm (ρ : Matrix (Bip d) (Bip d) ℂ) (hρ : IsState ρ) (m : ℝ) (hm : IsLeast (Xset ρ) m) :
    Tendsto (fun α : ℕ => weNorm (swapStd d) (localUnitaries d) α ρ) atTop (𝓝 (1 - (d : ℝ) * m)) := by
  set G := localUnitaries d with hGdef
  have := haar_prob G
  have hG : IsClosed (G : Set (unitaryGroup (Bip d) ℂ)) := local_closed
  set f : unitaryGroup (Bip d) ℂ → ℝ := fun U => wexp (swapStd d) U ρ with hfdef
  have hf : Continuous f := wexp_cont ρ
  have hf0 : ∀ U, 0 ≤ f U := wexp_nonneg ρ hρ.1
  set M : ℝ := 1 - (d : ℝ) * m with hMdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfM : ∀ U ∈ G, f U ≤ M := by
    intro U hU
    obtain ⟨x, hx, hfx⟩ := val_mem ρ hρ.2 U hU
    have := hm.2 hx
    show wexp (swapStd d) U ρ ≤ M
    rw [hfx, hMdef]
    nlinarith
  obtain ⟨U0, hU0G, hU0⟩ := val_attain ρ hρ.2 m hm.1
  have hM0 : 0 ≤ M := by
    have := hf0 U0
    simp only [hfdef] at this
    rw [hU0] at this
    exact this
  have hint : ∀ α : ℕ, Integrable (fun U => f U ^ α) (haarProb G) := integrable_pow G ρ
  have hmom0 : ∀ α : ℕ, 0 ≤ ∫ U, f U ^ α ∂(haarProb G) :=
    fun α => integral_nonneg (fun U => pow_nonneg (hf0 U) α)
  have hae : ∀ᵐ U ∂(haarProb G), U ∈ G := by
    rw [ae_iff]
    exact haar_null G hG
  have hup : ∀ α : ℕ, ∫ U, f U ^ α ∂(haarProb G) ≤ M ^ α := by
    intro α
    calc ∫ U, f U ^ α ∂(haarProb G) ≤ ∫ U, M ^ α ∂(haarProb G) :=
          integral_mono_ae (hint α) (integrable_const _)
            (hae.mono (fun U hU => pow_le_pow_left₀ (hf0 U) (hfM U hU) α))
      _ = M ^ α := by simp
  have hnorm : ∀ α : ℕ, weNorm (swapStd d) G α ρ = (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) :=
    fun α => rfl
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall (fun α => by
        rw [hnorm]
        exact lt_of_lt_of_le ha0 (Real.rpow_nonneg (hmom0 α) _))
    · set ε : ℝ := (M - a) / 2 with hε
      set V : Set (unitaryGroup (Bip d) ℂ) := {U | M - ε < f U} with hVdef
      have hV : IsOpen V := isOpen_lt continuous_const hf
      have hne : (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))).Nonempty := by
        refine ⟨U0, ?_, hU0G⟩
        show M - ε < f U0
        simp only [hfdef]
        rw [hU0]
        linarith
      have hpos := WitnessExpansion.lemma_1 G hG V hV hne
      set c : ℝ := ((haarProb G) (V ∩ (G : Set (unitaryGroup (Bip d) ℂ)))).toReal with hcdef
      have hc : 0 < c := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      have hlow : ∀ α : ℕ, 1 ≤ α → c ^ ((α : ℝ)⁻¹) * (M - ε) ≤ weNorm (swapStd d) G α ρ := by
        intro α hα
        have hMe : 0 ≤ M - ε := by rw [hε]; linarith
        have h1 : c * (M - ε) ^ α ≤ ∫ U, f U ^ α ∂(haarProb G) := by
          have hmeas : MeasurableSet (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))) :=
            hV.measurableSet.inter hG.measurableSet
          have hI : ∫ U, (V ∩ (G : Set (unitaryGroup (Bip d) ℂ))).indicator (fun _ => (M - ε) ^ α) U
              ∂(haarProb G) = c * (M - ε) ^ α := by
            rw [integral_indicator_const _ hmeas, smul_eq_mul, hcdef]
            rfl
          rw [← hI]
          apply integral_mono ((integrable_const _).indicator hmeas) (hint α)
          intro U
          by_cases hU : U ∈ V ∩ (G : Set (unitaryGroup (Bip d) ℂ))
          · rw [Set.indicator_of_mem hU]
            exact pow_le_pow_left₀ hMe (le_of_lt hU.1) α
          · rw [Set.indicator_of_notMem hU]
            exact pow_nonneg (hf0 U) α
        rw [hnorm]
        calc c ^ ((α : ℝ)⁻¹) * (M - ε) = (c * (M - ε) ^ α) ^ ((α : ℝ)⁻¹) := by
              rw [Real.mul_rpow hc.le (pow_nonneg hMe α), Real.pow_rpow_inv_natCast hMe (by omega)]
          _ ≤ (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) :=
              Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hMe α)) h1 (by positivity)
      have hlim : Tendsto (fun α : ℕ => c ^ ((α : ℝ)⁻¹) * (M - ε)) atTop (𝓝 (M - ε)) := by
        have := (tendsto_root c hc).mul_const (M - ε)
        simpa using this
      have hev := hlim.eventually (lt_mem_nhds (show a < M - ε by rw [hε]; linarith))
      filter_upwards [hev, eventually_ge_atTop 1] with α h1 h2
      exact lt_of_lt_of_le h1 (hlow α h2)
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with α hα
    rw [hnorm]
    calc (∫ U, f U ^ α ∂(haarProb G)) ^ ((α : ℝ)⁻¹) ≤ (M ^ α) ^ ((α : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hmom0 α) (hup α) (by positivity)
      _ = M := Real.pow_rpow_inv_natCast hM0 (by omega)
      _ < b := hb

lemma rsmul_eq (a : ℝ) (x : Matrix (Bip d) (Bip d) ℂ) : a • x = (a : ℂ) • x := by
  ext i j
  simp [Complex.real_smul]

lemma ptrans_add_smul (a b : ℝ) (x y : Matrix (Bip d) (Bip d) ℂ) :
    partialTransposeB (a • x + b • y) = a • partialTransposeB x + b • partialTransposeB y := by
  ext i j
  simp [partialTransposeB]

lemma psd_comb {x y : Matrix (Bip d) (Bip d) ℂ} (hx : x.PosSemidef) (hy : y.PosSemidef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a • x + b • y).PosSemidef := by
  rw [rsmul_eq, rsmul_eq]
  exact (hx.smul (Complex.zero_le_real.mpr ha)).add (hy.smul (Complex.zero_le_real.mpr hb))

lemma sep_props (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    σ.PosSemidef ∧ σ.trace = 1 ∧ (partialTransposeB σ).PosSemidef := by
  have hconv : Convex ℝ {σ : Matrix (Bip d) (Bip d) ℂ | σ.PosSemidef ∧ σ.trace = 1 ∧
      (partialTransposeB σ).PosSemidef} := by
    intro x hx y hy a b ha hb hab
    refine ⟨psd_comb hx.1 hy.1 ha hb, ?_, ?_⟩
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2.1, hy.2.1, Complex.real_smul,
        Complex.real_smul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
    · rw [ptrans_add_smul]
      exact psd_comb hx.2.2 hy.2.2 ha hb
  refine convexHull_min ?_ hconv hσ
  rintro _ ⟨σA, σB, hA, hB, rfl⟩
  refine ⟨hA.1.kronecker hB.1, ?_, ?_⟩
  · rw [Matrix.trace_kronecker, hA.2, hB.2, one_mul]
  · have : partialTransposeB (σA ⊗ₖ σB) = σA ⊗ₖ σBᵀ := by
      ext a b
      simp [partialTransposeB, kroneckerMap_apply, transpose_apply]
    rw [this]
    exact hA.1.kronecker hB.1.transpose

lemma expect_re_nonneg (X : Matrix (Bip d) (Bip d) ℂ) (hX : X.PosSemidef) (Φ : Bip d → ℂ) :
    0 ≤ (expect X Φ).re := by
  unfold expect
  exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg Φ)).1

lemma xset_nonneg (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    ∀ x ∈ Xset σ, 0 ≤ x := by
  rintro x ⟨Φ, _, rfl⟩
  exact expect_re_nonneg _ (sep_props σ hσ).2.2 Φ

lemma norm_le_of_bound (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ.PosSemidef) (B : ℝ) (hB : 0 ≤ B)
    (hfB : ∀ U ∈ localUnitaries d, wexp (swapStd d) U σ ≤ B) (α : ℕ) (hα : 1 ≤ α) :
    weNorm (swapStd d) (localUnitaries d) α σ ≤ B := by
  have := haar_prob (localUnitaries d)
  have hG : IsClosed ((localUnitaries d : Subgroup (unitaryGroup (Bip d) ℂ)) : Set (unitaryGroup (Bip d) ℂ)) :=
    local_closed
  have hae : ∀ᵐ U ∂(haarProb (localUnitaries d)), U ∈ localUnitaries d := by
    rw [ae_iff]
    exact haar_null _ hG
  have hf0 : ∀ U, 0 ≤ wexp (swapStd d) U σ := wexp_nonneg σ hσ
  have hup : ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d)) ≤ B ^ α := by
    calc ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))
        ≤ ∫ U, B ^ α ∂(haarProb (localUnitaries d)) :=
          integral_mono_ae (integrable_pow _ σ α) (integrable_const _)
            (hae.mono (fun U hU => pow_le_pow_left₀ (hf0 U) (hfB U hU) α))
      _ = B ^ α := by simp
  have h0 : 0 ≤ ∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d)) :=
    integral_nonneg (fun U => pow_nonneg (hf0 U) α)
  show (∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))) ^ ((α : ℝ)⁻¹) ≤ B
  calc (∫ U, (wexp (swapStd d) U σ) ^ α ∂(haarProb (localUnitaries d))) ^ ((α : ℝ)⁻¹)
      ≤ (B ^ α) ^ ((α : ℝ)⁻¹) := Real.rpow_le_rpow h0 hup (by positivity)
    _ = B := Real.pow_rpow_inv_natCast hB (by omega)

/-- A permutation matrix. -/
def permM (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℂ := fun i j => if σ i = j then 1 else 0

lemma permM_mem (σ : Equiv.Perm (Fin d)) : permM σ ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [if_true, one_mul]
    by_cases h : i = k
    · subst h; simp
    · rw [if_neg (show ¬ σ k = σ i from fun h' => h (σ.injective h').symm), if_neg h, star_zero]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wexp_le_one (σ : Matrix (Bip d) (Bip d) ℂ) (hσ : σ ∈ sepStates d) :
    ∀ U ∈ localUnitaries d, wexp (swapStd d) U σ ≤ 1 := by
  intro U hU
  obtain ⟨x, hx, hfx⟩ := val_mem σ (sep_props σ hσ).2.1 U hU
  have := xset_nonneg σ hσ x hx
  rw [hfx]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

lemma bdd_norm (α : ℕ) (hα : 1 ≤ α) :
    ∀ y ∈ (fun σ => weNorm (swapStd d) (localUnitaries d) α σ) '' sepStates d, y ≤ 1 := by
  rintro y ⟨σ, hσ, rfl⟩
  exact norm_le_of_bound σ (sep_props σ hσ).1 1 zero_le_one (wexp_le_one σ hσ) α hα

end T3

namespace T12

/-! ### The combinatorial identity -/

/-- Rising factorial `(d)_n`. -/
def P (d n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ((d : ℝ) + i)

def Q (d k m : ℕ) : ℝ := ∏ i ∈ Finset.range (m + 1), ((d : ℝ) + k - 1 + i)

def g (d m j : ℕ) : ℝ := (-1) ^ j * ((j + m).factorial : ℝ) / P d (j + m)

def S (d k m : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * g d m j

def F (d k m : ℕ) : ℝ := ((d : ℝ) - 1) * (m.factorial : ℝ) / Q d k m

lemma g_succ (d m j : ℕ) : g d m (j + 1) = - g d (m + 1) j := by
  unfold g
  rw [show j + 1 + m = j + (m + 1) by ring, pow_succ]
  ring

lemma S_succ (d k m : ℕ) : S d (k + 1) m = S d k m - S d k (m + 1) := by
  unfold S
  rw [Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * g d m (j + 1) =
      - ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * g d (m + 1) j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [g_succ]; ring
  have h2 : ∑ j ∈ Finset.range (k + 1), (k.choose (j + 1) : ℝ) * g d m (j + 1) +
      ((k + 1).choose 0 : ℝ) * g d m 0 = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * g d m j := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    conv_rhs => rw [Finset.sum_range_succ']
    simp
  linarith

lemma Q_succ (d k m : ℕ) : Q d k (m + 1) = Q d k m * ((d : ℝ) + k - 1 + (m + 1 : ℕ)) := by
  unfold Q
  rw [Finset.prod_range_succ]

lemma Q_shift (d k m : ℕ) : Q d (k + 1) m * ((d : ℝ) + k - 1) = Q d k (m + 1) := by
  unfold Q
  rw [Finset.prod_range_succ' _ (m + 1)]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    ring
  · simp

lemma Q_pos (d k m : ℕ) (hd : 2 ≤ d) : 0 < Q d k m := by
  unfold Q
  apply Finset.prod_pos
  intro i _
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

lemma P_pos (d n : ℕ) (hd : 1 ≤ d) : 0 < P d n := by
  unfold P
  apply Finset.prod_pos
  intro i _
  positivity

lemma F_rec (d k m : ℕ) (hd : 2 ≤ d) : F d k m - F d k (m + 1) = F d (k + 1) m := by
  have hQ := Q_pos d k m hd
  have hQ1 := Q_pos d (k + 1) m hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : (0 : ℝ) < (d : ℝ) + k - 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have e1 := Q_succ d k m
  have e2 := Q_shift d k m
  unfold F
  rw [e1]
  have e3 : Q d (k + 1) m = Q d k m * ((d : ℝ) + k - 1 + (m + 1 : ℕ)) / ((d : ℝ) + k - 1) := by
    rw [← e1, ← e2]; field_simp
  rw [e3, Nat.factorial_succ]
  have hm : (0 : ℝ) < (d : ℝ) + k - 1 + (m + 1 : ℕ) := by positivity
  field_simp
  push_cast
  ring

lemma Q_zero (d m : ℕ) : Q d 0 m = ((d : ℝ) - 1) * P d m := by
  unfold Q P
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    ring

lemma S_eq_F (d : ℕ) (hd : 2 ≤ d) : ∀ k m, S d k m = F d k m := by
  intro k
  induction k with
  | zero =>
    intro m
    unfold S F g
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hP := P_pos d m (by omega)
    rw [Finset.sum_range_one, Q_zero]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_zero, zero_add]
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  | succ k ih =>
    intro m
    rw [S_succ, ih, ih, F_rec d k m hd]

lemma S_zero (d k : ℕ) (hd : 2 ≤ d) : S d k 0 = ((d : ℝ) - 1) / ((d : ℝ) + k - 1) := by
  rw [S_eq_F d hd]
  unfold F Q
  simp

/-! ### Haar moments of a column -/

lemma haar_prob1 {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

lemma haar_inv (d : ℕ) (U : unitaryGroup (Fin d) ℂ) :
    (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))).map (fun V => U * V) = haarProb ⊤ := by
  unfold haarProb
  have hU : U ∈ (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_top U)
  set u : (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure := ⟨U, hU⟩ with hu
  rw [Measure.map_map (measurable_const_mul U) measurable_subtype_coe]
  have : (fun V => U * V) ∘ (Subtype.val : (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)).topologicalClosure →
      unitaryGroup (Fin d) ℂ) = Subtype.val ∘ (fun w => u * w) := by
    funext w; rfl
  rw [this, ← Measure.map_map measurable_subtype_coe (measurable_const_mul u),
    map_mul_left_eq_self]

lemma hσ (d : ℕ) : (instMeasurableUnitaryGroup : MeasurableSpace (unitaryGroup (Fin d) ℂ)) =
    Subtype.instMeasurableSpace := by
  rw [@BorelSpace.measurable_eq (IncoherentPurity.Adaptive.Unitary d) _ Subtype.instMeasurableSpace _]
  rfl

lemma cast_prob {X : Type} (m1 m2 : MeasurableSpace X) (h : m1 = m2) (μ : @Measure X m1)
    (hμ : @IsProbabilityMeasure X m1 μ) :
    @IsProbabilityMeasure X m2 (cast (congrArg (@Measure X) h) μ) := by
  subst h; exact hμ

lemma cast_map_self {X : Type} (m1 m2 : MeasurableSpace X) (h : m1 = m2) (μ : @Measure X m1)
    (f : X → X) : @Measure.map X X m2 m2 f (cast (congrArg (@Measure X) h) μ) =
      cast (congrArg (@Measure X) h) (@Measure.map X X m1 m1 f μ) := by
  subst h; rfl

lemma cast_map {X Y : Type} (m1 m2 : MeasurableSpace X) (mY : MeasurableSpace Y) (h : m1 = m2)
    (μ : @Measure X m1) (f : X → Y) :
    @Measure.map X Y m2 mY f (cast (congrArg (@Measure X) h) μ) = @Measure.map X Y m1 mY f μ := by
  subst h; rfl

/-- The Haar measure of `U(d)` as a `HaarBasis`. -/
def HB (d : ℕ) : IncoherentPurity.Adaptive.HaarBasis d where
  law := cast (congrArg (@Measure (unitaryGroup (Fin d) ℂ)) (hσ d))
    (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))
  probability := cast_prob _ _ (hσ d) _ (haar_prob1 _)
  invariant := by
    intro U
    rw [cast_map_self _ _ (hσ d), haar_inv d U]

lemma cont_entry (d : ℕ) (i j : Fin d) :
    Continuous (fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

lemma integrable_cont {d : ℕ} (f : unitaryGroup (Fin d) ℂ → ℝ) (hf : Continuous f) :
    Integrable f (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) := by
  have := haar_prob1 (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, rfl⟩)

lemma mom (d : ℕ) (hd : 0 < d) (r : ℕ) :
    ∫ U, (‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2) ^ r
      ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = (r.factorial : ℝ) / P d r := by
  have h := (IncoherentPurity.Adaptive.haar_moments hd (HB d) r).2
  have h2 := congrFun (congrFun h (fun _ => (⟨0, hd⟩ : Fin d))) (fun _ => (⟨0, hd⟩ : Fin d))
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    IncoherentPurity.Adaptive.permutationOp, IncoherentPurity.Adaptive.tensorPower,
    IncoherentPurity.Adaptive.outer] at h2
  have hpure : IncoherentPurity.Adaptive.pureHaar (HB d) =
      (haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))).map
        (fun U : unitaryGroup (Fin d) ℂ => fun i => (U : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩) := by
    unfold IncoherentPurity.Adaptive.pureHaar
    rw [dif_pos hd]
    exact cast_map _ _ _ (hσ d) _ _
  rw [hpure] at h2
  have hmeas : Measurable (fun U : unitaryGroup (Fin d) ℂ => fun i => (U : Matrix (Fin d) (Fin d) ℂ) i ⟨0, hd⟩) :=
    (continuous_pi (fun i => cont_entry d i ⟨0, hd⟩)).measurable
  rw [integral_map hmeas.aemeasurable] at h2
  · have e1 : ∀ U : unitaryGroup (Fin d) ℂ,
        (∏ _k : Fin r, (U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩ *
          star ((U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩)) =
        (((‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2) ^ r : ℝ) : ℂ) := by
      intro U
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp only [e1] at h2
    rw [integral_complex_ofReal] at h2
    have e2 : (∑ x : Equiv.Perm (Fin r), (if (fun _ : Fin r => (⟨0, hd⟩ : Fin d)) =
        (fun _ : Fin r => (⟨0, hd⟩ : Fin d)) ∘ ⇑x.symm then (1 : ℂ) else 0)) = (r.factorial : ℂ) := by
      have hc : ∀ x : Equiv.Perm (Fin r), ((fun _ : Fin r => (⟨0, hd⟩ : Fin d)) =
          (fun _ : Fin r => (⟨0, hd⟩ : Fin d)) ∘ ⇑x.symm) := fun x => rfl
      rw [Finset.sum_congr rfl (fun (x : Equiv.Perm (Fin r)) _ => if_pos (hc x))]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp
    rw [e2] at h2
    have h3 : ((∫ U, (‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2) ^ r
        ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) : ℝ) : ℂ) =
        (((r.factorial : ℝ) / P d r : ℝ) : ℂ) := by
      rw [h2]
      unfold P
      rw [Complex.real_smul]
      push_cast
      rw [Fin.prod_univ_eq_prod_range (fun i => (d : ℂ) + (i : ℂ)) r]
      ring
    exact_mod_cast h3
  · exact (Continuous.aestronglyMeasurable (by
      have : Continuous (fun v : Fin d → ℂ => ∏ _k : Fin r, v ⟨0, hd⟩ * star (v ⟨0, hd⟩)) := by
        fun_prop
      exact this))

lemma mom1 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∫ U, (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2) ^ k
      ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = ((d : ℝ) - 1) / ((d : ℝ) + k - 1) := by
  have hd0 : 0 < d := by omega
  set X : unitaryGroup (Fin d) ℂ → ℝ := fun U => ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd0⟩ ⟨0, hd0⟩‖ ^ 2
    with hX
  have hXc : Continuous X := (continuous_norm.comp (cont_entry d _ _)).pow 2
  have e1 : ∀ U, (1 - X U) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((-1) ^ j * X U ^ j) := by
    intro U
    rw [show (1 - X U) = (-X U + 1) by ring, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, neg_pow]
    ring
  show ∫ U, (1 - X U) ^ k ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = _
  simp only [e1]
  have hsum := integral_finset_sum (μ := haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))
    (Finset.range (k + 1)) (f := fun j U => (k.choose j : ℝ) * ((-1) ^ j * X U ^ j))
    (fun j _ => (integrable_cont _ ((hXc.pow j).const_mul _)).const_mul _)
  rw [hsum]
  simp only [integral_const_mul]
  have e2 : ∀ j, ∫ U, X U ^ j ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) =
      (j.factorial : ℝ) / P d j := fun j => mom d hd0 j
  simp only [e2]
  rw [← S_zero d k hd]
  unfold S g
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [add_zero]
  ring

/-! ### The separable states as the convex hull of an orbit -/

variable {d : ℕ}

lemma conj_proj {D : Type} [Fintype D] [DecidableEq D] (W : Matrix D D ℂ) (v : D → ℂ) :
    W * proj v * Wᴴ = proj (W *ᵥ v) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma proj_kron (a b : Fin d → ℂ) : proj (fun p : Bip d => a p.1 * b p.2) = proj a ⊗ₖ proj b := by
  ext p q
  simp only [proj, vecMulVec_apply, kroneckerMap_apply, Pi.star_apply, star_mul']
  ring

lemma state_proj {D : Type} [Fintype D] [DecidableEq D] (a : D → ℂ) (ha : star a ⬝ᵥ a = 1) :
    IsState (proj a) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star a, ?_⟩
  rw [← ha]
  unfold proj Matrix.trace dotProduct
  simp only [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma col_unit (U : unitaryGroup (Fin d) ℂ) (j : Fin d) :
    star (fun x => (U : Matrix (Fin d) (Fin d) ℂ) x j) ⬝ᵥ (fun x => (U : Matrix (Fin d) (Fin d) ℂ) x j) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  unfold dotProduct
  simp [Matrix.star_apply]

lemma kron_mulVec_single (UA UB : Matrix (Fin d) (Fin d) ℂ) (i0 : Fin d) :
    (UA ⊗ₖ UB) *ᵥ (Pi.single (i0, i0) 1 : Bip d → ℂ) = fun p => UA p.1 i0 * UB p.2 i0 := by
  funext p
  simp [mulVec, dotProduct, kroneckerMap_apply, Pi.single_apply]

lemma spec (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.IsHermitian) :
    σ = ∑ i, ((hσ.eigenvalues i : ℝ) : ℂ) •
      proj (fun x => (hσ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) x i) := by
  have h := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  ext x y
  conv_lhs => rw [h]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
    vecMulVec_apply, Pi.star_apply, smul_eq_mul, Matrix.star_apply, Function.comp_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp only [if_true]
    simp [RCLike.ofReal]
    ring
  · intro j _ hj
    rw [if_neg hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma perm_col (V : Matrix (Fin d) (Fin d) ℂ) (i0 i : Fin d) :
    (fun x => (V * T3.permM (Equiv.swap i0 i)) x i0) = fun x => V x i := by
  funext x
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [T3.permM]
  · intro y _ hy
    simp only [T3.permM]
    rw [if_neg, mul_zero]
    intro h
    apply hy
    have := congrArg (Equiv.swap i0 i) h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kron_sum (cA cB : Fin d → ℝ) (PA PB : Fin d → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, ((cA i : ℝ) : ℂ) • PA i) ⊗ₖ (∑ j, ((cB j : ℝ) : ℂ) • PB j) =
      ∑ p : Fin d × Fin d, (cA p.1 * cB p.2) • (PA p.1 ⊗ₖ PB p.2) := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Complex.real_smul]
  push_cast
  ring

lemma sep_eq (hd : 0 < d) : sepStates d = convexHull ℝ {ρ | ∃ U ∈ localUnitaries d,
    ρ = (U : Matrix (Bip d) (Bip d) ℂ) * proj (Pi.single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d)) 1) *
      star (U : Matrix (Bip d) (Bip d) ℂ)} := by
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨σA, σB, hA, hB, rfl⟩
    have hdecA := spec σA hA.1.1
    have hdecB := spec σB hB.1.1
    have hsumA : ∑ i, hA.1.1.eigenvalues i = 1 := by
      have h1 := hA.2
      rw [hA.1.1.trace_eq_sum_eigenvalues] at h1
      have h2 := congrArg Complex.re h1
      simpa using h2
    have hsumB : ∑ i, hB.1.1.eigenvalues i = 1 := by
      have h1 := hB.2
      rw [hB.1.1.trace_eq_sum_eigenvalues] at h1
      have h2 := congrArg Complex.re h1
      simpa using h2
    rw [hdecA, hdecB, kron_sum]
    refine Convex.sum_mem (convex_convexHull ℝ _) (fun p _ => mul_nonneg (hA.1.eigenvalues_nonneg _)
      (hB.1.eigenvalues_nonneg _)) ?_ (fun p _ => subset_convexHull ℝ _ ?_)
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsumB, mul_one]
      exact hsumA
    · set VA : unitaryGroup (Fin d) ℂ := hA.1.1.eigenvectorUnitary
      set VB : unitaryGroup (Fin d) ℂ := hB.1.1.eigenvectorUnitary
      set UA : unitaryGroup (Fin d) ℂ := VA * ⟨T3.permM (Equiv.swap i0 p.1), T3.permM_mem _⟩
      set UB : unitaryGroup (Fin d) ℂ := VB * ⟨T3.permM (Equiv.swap i0 p.2), T3.permM_mem _⟩
      refine ⟨⟨(UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ), T3.kron_mem UA UB⟩,
        Subgroup.subset_closure ⟨UA, UB, rfl⟩, ?_⟩
      rw [Matrix.star_eq_conjTranspose, conj_proj]
      show _ = proj (((UA : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (UB : Matrix (Fin d) (Fin d) ℂ)) *ᵥ _)
      rw [kron_mulVec_single, proj_kron (fun x => (UA : Matrix (Fin d) (Fin d) ℂ) x i0)
        (fun x => (UB : Matrix (Fin d) (Fin d) ℂ) x i0)]
      have e1 : (fun x => (UA : Matrix (Fin d) (Fin d) ℂ) x i0) =
          fun x => (VA : Matrix (Fin d) (Fin d) ℂ) x p.1 := perm_col _ i0 p.1
      have e2 : (fun x => (UB : Matrix (Fin d) (Fin d) ℂ) x i0) =
          fun x => (VB : Matrix (Fin d) (Fin d) ℂ) x p.2 := perm_col _ i0 p.2
      rw [show (fun x => (UA : Matrix (Fin d) (Fin d) ℂ) x i0) = _ from e1,
        show (fun x => (UB : Matrix (Fin d) (Fin d) ℂ) x i0) = _ from e2]
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨U, hU, rfl⟩
    rw [T3.local_eq] at hU
    obtain ⟨UA, UB, hUeq⟩ := hU
    apply subset_convexHull
    refine ⟨proj (fun x => (UA : Matrix (Fin d) (Fin d) ℂ) x i0),
      proj (fun x => (UB : Matrix (Fin d) (Fin d) ℂ) x i0),
      state_proj _ (col_unit UA i0), state_proj _ (col_unit UB i0), ?_⟩
    rw [Matrix.star_eq_conjTranspose, conj_proj, hUeq, kron_mulVec_single,
      proj_kron (fun x => (UA : Matrix (Fin d) (Fin d) ℂ) x i0) (fun x => (UB : Matrix (Fin d) (Fin d) ℂ) x i0)]

lemma trace_proj {D : Type} [Fintype D] [DecidableEq D] (w : D → ℂ) :
    (proj w).trace = ∑ a, w a * star (w a) := by
  unfold proj Matrix.trace
  simp [vecMulVec_apply]

lemma integrand_eq (hd : 0 < d) (U : unitaryGroup (Fin d) ℂ) :
    (((1 - swapOp d) * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) *
      proj (Pi.single ((⟨0, hd⟩ : Fin d), (⟨0, hd⟩ : Fin d)) 1) *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (U : Matrix (Fin d) (Fin d) ℂ))).trace).re =
      1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2 := by
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  set W : Matrix (Bip d) (Bip d) ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)
  have hW : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ star (U : Matrix (Fin d) (Fin d) ℂ) = Wᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, Matrix.star_eq_conjTranspose]
  rw [hW, Matrix.mul_assoc (1 - swapOp d), Matrix.mul_assoc (1 - swapOp d)]
  rw [conj_proj, kron_mulVec_single]
  set w : Bip d → ℂ := fun p => (1 : Matrix (Fin d) (Fin d) ℂ) p.1 i0 * (U : Matrix (Fin d) (Fin d) ℂ) p.2 i0
    with hw
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, T3.trace_swap, trace_proj]
  have h1 : ∑ a, w a * star (w a) = 1 := by
    have := col_unit U i0
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
    · simp only [hw, Matrix.one_apply_eq, one_mul]
      rw [← this]
      unfold dotProduct
      refine Finset.sum_congr rfl (fun μ _ => ?_)
      simp [mul_comm]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro μ _
      simp [hw, Matrix.one_apply_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ i : Fin d, ∑ μ : Fin d, proj w (μ, i) (i, μ) =
      (U : Matrix (Fin d) (Fin d) ℂ) i0 i0 * star ((U : Matrix (Fin d) (Fin d) ℂ) i0 i0) := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp [proj, vecMulVec_apply, hw]
      · intro μ _ hμ
        simp [proj, vecMulVec_apply, hw, Matrix.one_apply_ne hμ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro μ _
      simp [proj, vecMulVec_apply, hw, Matrix.one_apply_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_re, Complex.one_re]
  rw [Complex.ofReal_re]

lemma thr_eq_R (O : Matrix (Bip d) (Bip d) ℂ) (G : Subgroup (unitaryGroup (Bip d) ℂ)) (α : ℕ)
    (Fs : Set (Matrix (Bip d) (Bip d) ℂ)) : weThreshold O G α Fs = weThresholdR O G (α : ℝ) Fs := by
  unfold weThreshold weThresholdR
  congr 1
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    unfold weNorm weNormR weMoment weMomentR
    simp only [Real.rpow_natCast]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨σ, hσ, ?_⟩
    unfold weNorm weNormR weMoment weMomentR
    simp only [Real.rpow_natCast]

lemma thr (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) :
    weThreshold (swapStd d) (localUnitaries d) α (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + α - 1)) ^ ((α : ℝ)⁻¹) := by
  have hd0 : 0 < d := by omega
  set i0 : Fin d := ⟨0, hd0⟩ with hi0
  set ψ0 : Bip d → ℂ := Pi.single (i0, i0) 1 with hψ0
  have hψ0u : IsUnitVec ψ0 := by
    unfold IsUnitVec dotProduct
    rw [Finset.sum_eq_single (i0, i0)]
    · simp [hψ0]
    · intro b _ hb; simp [hψ0, Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [thr_eq_R, sep_eq hd0]
  have obs := WitnessExpansion.observation_1 (swapStd d) T3.swapStd_psd (localUnitaries d)
    T3.local_closed ψ0 hψ0u
  have hmem : proj ψ0 ∈ {ρ | ∃ U ∈ localUnitaries d,
      ρ = (U : Matrix (Bip d) (Bip d) ℂ) * proj ψ0 * star (U : Matrix (Bip d) (Bip d) ℂ)} :=
    ⟨1, Subgroup.one_mem _, by simp⟩
  rw [obs.1 (α : ℝ) (by exact_mod_cast hα) (proj ψ0) hmem]
  unfold weNormR
  have hst : IsState (proj ψ0) := state_proj ψ0 hψ0u
  rw [WitnessExpansion.lemma_3 d (α : ℝ) (by positivity) (proj ψ0) hst]
  congr 1
  simp only [hψ0, hi0, integrand_eq hd0, Real.rpow_natCast]
  exact mom1 d hd α

/-! ### Asymptotics -/

lemma logT (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) :
    Real.log (weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) =
      (Real.log ((d : ℝ) - 1) - Real.log ((d : ℝ) + α - 1)) / α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) + α - 1 := by linarith
  rw [thr hd α hα, Real.log_rpow (div_pos h1 h2), Real.log_div h1.ne' h2.ne']
  field_simp

lemma key_r (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) :
    Real.log (weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) +
      Real.log ((α : ℝ) / ((d : ℝ) - 1)) / α = (Real.log α - Real.log ((d : ℝ) + α - 1)) / α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [logT hd α hα, Real.log_div (by positivity) h1.ne']
  field_simp
  ring

lemma r_bound (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) :
    |(Real.log α - Real.log ((d : ℝ) + α - 1)) / α| ≤ ((d : ℝ) - 1) / (α : ℝ) ^ 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hαpos : (0 : ℝ) < α := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) + α - 1 := by linarith
  have e : Real.log ((d : ℝ) + α - 1) - Real.log α = Real.log (((d : ℝ) + α - 1) / α) :=
    (Real.log_div h2.ne' hαpos.ne').symm
  have hl0 : 0 ≤ Real.log (((d : ℝ) + α - 1) / α) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hαpos]; linarith
  have hl1 : Real.log (((d : ℝ) + α - 1) / α) ≤ ((d : ℝ) + α - 1) / α - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h2 hαpos)
  have hl2 : ((d : ℝ) + α - 1) / α - 1 = ((d : ℝ) - 1) / α := by field_simp; ring
  rw [abs_div, abs_of_pos hαpos, abs_sub_comm, e, abs_of_nonneg hl0, div_le_div_iff₀ hαpos (by positivity)]
  have := hl1.trans (le_of_eq hl2)
  rw [le_div_iff₀ hαpos] at this
  nlinarith

lemma asym_b (hd : 2 ≤ d) :
    (fun α : ℕ => Real.log (weThreshold (swapStd d) (localUnitaries d) α (sepStates d)) +
      Real.log ((α : ℝ) / ((d : ℝ) - 1)) / α) =O[atTop] (fun α : ℕ => 1 / (α : ℝ) ^ 2) := by
  apply IsBigO.of_bound ((d : ℝ) - 1)
  filter_upwards [eventually_ge_atTop 1] with α hα
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  rw [key_r hd α hα, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (α : ℝ) ^ 2)]
  calc |(Real.log α - Real.log ((d : ℝ) + α - 1)) / α| ≤ ((d : ℝ) - 1) / (α : ℝ) ^ 2 := r_bound hd α hα
    _ = ((d : ℝ) - 1) * (1 / (α : ℝ) ^ 2) := by ring

lemma asym_c (hd : 2 ≤ d) :
    (fun α : ℕ => weThreshold (swapStd d) (localUnitaries d) α (sepStates d) -
      (1 - Real.log ((α : ℝ) / ((d : ℝ) - 1)) / α)) =O[atTop]
      (fun α : ℕ => Real.log (α : ℝ) ^ 2 / (α : ℝ) ^ 2) := by
  apply IsBigO.of_bound (4 + ((d : ℝ) - 1))
  filter_upwards [eventually_ge_atTop (max 3 d)] with α hα
  have hα3 : 3 ≤ α := le_of_max_le_left hα
  have hαd : d ≤ α := le_of_max_le_right hα
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα' : (3 : ℝ) ≤ α := by exact_mod_cast hα3
  have hαd' : (d : ℝ) ≤ α := by exact_mod_cast hαd
  have hαpos : (0 : ℝ) < α := by linarith
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) + α - 1 := by linarith
  set T := weThreshold (swapStd d) (localUnitaries d) α (sepStates d) with hTdef
  have hTpos : 0 < T := by
    rw [hTdef, thr hd α (by omega)]
    exact Real.rpow_pos_of_pos (div_pos h1 h2) _
  set y := Real.log T with hy
  have hTy : T = Real.exp y := (Real.exp_log hTpos).symm
  set L := Real.log ((α : ℝ) / ((d : ℝ) - 1)) with hL
  have hr : y + L / α = (Real.log α - Real.log ((d : ℝ) + α - 1)) / α := key_r hd α (by omega)
  have hrb := r_bound hd α (by omega)
  have hyv : y = -(Real.log (((d : ℝ) + α - 1) / ((d : ℝ) - 1))) / α := by
    rw [hy, logT hd α (by omega), Real.log_div h2.ne' h1.ne']
    ring
  have hlog0 : 0 ≤ Real.log (((d : ℝ) + α - 1) / ((d : ℝ) - 1)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h1]; linarith
  have hlog1 : Real.log (((d : ℝ) + α - 1) / ((d : ℝ) - 1)) ≤ α / ((d : ℝ) - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
    have e : ((d : ℝ) + α - 1) / ((d : ℝ) - 1) - 1 = α / ((d : ℝ) - 1) := by field_simp; ring
    linarith
  have hy1 : |y| ≤ 1 := by
    rw [hyv, abs_div, abs_neg, abs_of_nonneg hlog0, abs_of_pos hαpos, div_le_one hαpos]
    calc Real.log (((d : ℝ) + α - 1) / ((d : ℝ) - 1)) ≤ α / ((d : ℝ) - 1) := hlog1
      _ ≤ α := div_le_self hαpos.le (by linarith)
  have hlogα : 1 ≤ Real.log α := by
    rw [Real.le_log_iff_exp_le hαpos]
    have := Real.exp_one_lt_d9
    linarith
  have hy2 : |y| ≤ 2 * Real.log α / α := by
    rw [hyv, abs_div, abs_neg, abs_of_nonneg hlog0, abs_of_pos hαpos]
    apply div_le_div_of_nonneg_right _ hαpos.le
    have e1 : Real.log (((d : ℝ) + α - 1) / ((d : ℝ) - 1)) =
        Real.log ((d : ℝ) + α - 1) - Real.log ((d : ℝ) - 1) := Real.log_div h2.ne' h1.ne'
    have e2 : 0 ≤ Real.log ((d : ℝ) - 1) := Real.log_nonneg (by linarith)
    have e3 : Real.log ((d : ℝ) + α - 1) ≤ Real.log (2 * α) :=
      Real.log_le_log h2 (by linarith)
    have e4 : Real.log (2 * α) = Real.log 2 + Real.log α := Real.log_mul (by norm_num) hαpos.ne'
    have e5 : Real.log 2 ≤ Real.log α := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hexp : |Real.exp y - 1 - y| ≤ y ^ 2 := Real.abs_exp_sub_one_sub_id_le hy1
  have hysq : y ^ 2 ≤ 4 * (Real.log α ^ 2 / (α : ℝ) ^ 2) := by
    have h0 : 0 ≤ 2 * Real.log α / α := le_trans (abs_nonneg _) hy2
    calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ (2 * Real.log α / α) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy2 2
      _ = 4 * (Real.log α ^ 2 / (α : ℝ) ^ 2) := by ring
  have hrb2 : ((d : ℝ) - 1) / (α : ℝ) ^ 2 ≤ ((d : ℝ) - 1) * (Real.log α ^ 2 / (α : ℝ) ^ 2) := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 1 ≤ Real.log α ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 ≤ Real.log α ^ 2 / (α : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  have eq : T - (1 - L / α) = (Real.exp y - 1 - y) + (y + L / α) := by rw [← hTy]; ring
  rw [eq, hr]
  calc |Real.exp y - 1 - y + (Real.log α - Real.log ((d : ℝ) + α - 1)) / α|
      ≤ |Real.exp y - 1 - y| + |(Real.log α - Real.log ((d : ℝ) + α - 1)) / α| := abs_add_le _ _
    _ ≤ 4 * (Real.log α ^ 2 / (α : ℝ) ^ 2) + ((d : ℝ) - 1) * (Real.log α ^ 2 / (α : ℝ) ^ 2) := by
        linarith
    _ = (4 + ((d : ℝ) - 1)) * (Real.log α ^ 2 / (α : ℝ) ^ 2) := by ring

/-! ### Real moments via Weierstrass approximation -/

/-- The weight `(d-1) y^{d-2}`. -/
def wt (d : ℕ) (y : ℝ) : ℝ := ((d : ℝ) - 1) * y ^ (d - 2)

lemma Lam_pow (hd : 2 ≤ d) (k : ℕ) :
    ∫ y in (0 : ℝ)..1, y ^ k * wt d y = ((d : ℝ) - 1) / ((d : ℝ) + k - 1) := by
  have e : ∀ y : ℝ, y ^ k * wt d y = ((d : ℝ) - 1) * y ^ (k + (d - 2)) := by
    intro y; unfold wt; rw [pow_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hc : ((k + (d - 2) : ℕ) : ℝ) + 1 = (d : ℝ) + k - 1 := by
    push_cast [show 2 ≤ d from hd]
    ring
  rw [hc, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

lemma wt_cont (d : ℕ) : Continuous (wt d) := by
  unfold wt; fun_prop

lemma wt_nonneg (hd : 2 ≤ d) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ wt d y := by
  unfold wt
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_nonneg (by linarith) (pow_nonneg hy _)

lemma Y_mem (hd : 0 < d) (U : unitaryGroup (Fin d) ℂ) :
    1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ≤ 1 := entry_norm_bound_of_unitary U.2 _ _
  have h0 : 0 ≤ ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ := norm_nonneg _
  constructor <;> nlinarith

lemma Y_cont (hd : 0 < d) : Continuous (fun U : unitaryGroup (Fin d) ℂ =>
    1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd⟩ ⟨0, hd⟩‖ ^ 2) :=
  continuous_const.sub ((continuous_norm.comp (cont_entry d _ _)).pow 2)

lemma poly_eq (hd : 2 ≤ d) (p : Polynomial ℝ) :
    ∫ U, p.eval (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2)
      ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) =
      ∫ y in (0 : ℝ)..1, p.eval y * wt d y := by
  have hd0 : 0 < d := by omega
  set Y : unitaryGroup (Fin d) ℂ → ℝ := fun U => 1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd0⟩ ⟨0, hd0⟩‖ ^ 2
    with hY
  have hYc : Continuous Y := Y_cont hd0
  show ∫ U, p.eval (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = _
  simp only [Polynomial.eval_eq_sum_range]
  have hsum := integral_finset_sum (μ := haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))
    (Finset.range (p.natDegree + 1)) (f := fun k U => p.coeff k * Y U ^ k)
    (fun k _ => (integrable_cont _ ((hYc.pow k).const_mul _)))
  rw [hsum]
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum (fun k _ => by
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul (continuous_pow k)).mul (wt_cont d))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul]
  have e : ∀ y : ℝ, p.coeff k * y ^ k * wt d y = p.coeff k * (y ^ k * wt d y) := fun y => by ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, Lam_pow hd k]
  congr 1
  exact mom1 d hd k

lemma cont_eq (hd : 2 ≤ d) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
    ∫ U, g (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2)
      ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) =
      ∫ y in (0 : ℝ)..1, g y * wt d y := by
  have hd0 : 0 < d := by omega
  have := haar_prob1 (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))
  set Y : unitaryGroup (Fin d) ℂ → ℝ := fun U => 1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, hd0⟩ ⟨0, hd0⟩‖ ^ 2
    with hY
  have hYc : Continuous Y := Y_cont hd0
  have hYm : ∀ U, Y U ∈ Set.Icc (0 : ℝ) 1 := Y_mem hd0
  show ∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = _
  have hgY : Continuous (fun U => g (Y U)) :=
    hg.comp_continuous hYc hYm
  have hLam1 : ∫ y in (0 : ℝ)..1, wt d y = 1 := by
    have := Lam_pow hd 0
    simp only [pow_zero, one_mul, Nat.cast_zero, add_zero] at this
    rw [this]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact div_self (by linarith)
  have hwi : IntervalIntegrable (wt d) MeasureTheory.volume 0 1 := (wt_cont d).intervalIntegrable _ _
  -- the bound for any ε
  have key : ∀ ε > 0, |∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) -
      ∫ y in (0 : ℝ)..1, g y * wt d y| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
    have hpe := poly_eq hd p
    have h1 : |∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) -
        ∫ U, p.eval (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))| ≤ ε := by
      have hpY : Continuous (fun U => p.eval (Y U)) := (Polynomial.continuous p).comp hYc
      rw [← integral_sub (integrable_cont _ hgY) (integrable_cont _ hpY)]
      have := norm_integral_le_of_norm_le_const (μ := haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))
        (C := ε) (f := fun U => g (Y U) - p.eval (Y U))
        (Filter.Eventually.of_forall (fun U => by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp (Y U) (hYm U)).le))
      rw [Real.norm_eq_abs] at this
      simpa using this
    have h2 : |(∫ y in (0 : ℝ)..1, p.eval y * wt d y) - ∫ y in (0 : ℝ)..1, g y * wt d y| ≤ ε := by
      have hi1 : IntervalIntegrable (fun y => p.eval y * wt d y) MeasureTheory.volume 0 1 :=
        ((Polynomial.continuous p).mul (wt_cont d)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => g y * wt d y) MeasureTheory.volume 0 1 :=
        (hg.mul (wt_cont d).continuousOn).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hb := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) zero_le_one
        (f := fun y => p.eval y * wt d y - g y * wt d y) (g := fun y => ε * wt d y)
        (Filter.Eventually.of_forall (fun y hy => by
          have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
          rw [Real.norm_eq_abs, show p.eval y * wt d y - g y * wt d y = (p.eval y - g y) * wt d y by ring,
            abs_mul, abs_of_nonneg (wt_nonneg hd y hy'.1)]
          exact mul_le_mul_of_nonneg_right (hp y hy').le (wt_nonneg hd y hy'.1)))
        (hwi.const_mul ε)
      rw [intervalIntegral.integral_const_mul, hLam1, mul_one, Real.norm_eq_abs] at hb
      exact hb
    calc |∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) - ∫ y in (0 : ℝ)..1, g y * wt d y|
        = |(∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) -
            ∫ U, p.eval (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ)))) +
          ((∫ y in (0 : ℝ)..1, p.eval y * wt d y) - ∫ y in (0 : ℝ)..1, g y * wt d y)| := by
          rw [show ∫ U, p.eval (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) =
            ∫ y in (0 : ℝ)..1, p.eval y * wt d y from hpe]
          ring_nf
      _ ≤ ε + ε := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * ε := by ring
  by_contra hne
  have hpos : 0 < |∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) -
      ∫ y in (0 : ℝ)..1, g y * wt d y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have := key (|∫ U, g (Y U) ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) -
      ∫ y in (0 : ℝ)..1, g y * wt d y| / 3) (by positivity)
  linarith

lemma Lam_rpow (hd : 2 ≤ d) (α : ℝ) (hα : 0 < α) :
    ∫ y in (0 : ℝ)..1, y ^ α * wt d y = ((d : ℝ) - 1) / ((d : ℝ) + α - 1) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set β : ℝ := ((d - 2 : ℕ) : ℝ) with hβ
  have hβv : β = (d : ℝ) - 2 := by rw [hβ]; push_cast [hd]; ring
  have e : ∀ y ∈ Set.uIcc (0 : ℝ) 1, y ^ α * wt d y = ((d : ℝ) - 1) * y ^ (α + β) := by
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    unfold wt
    rw [Real.rpow_add' hy.1 (by rw [hβv]; linarith), hβ, Real.rpow_natCast]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by rw [hβv]; linarith))]
  rw [Real.one_rpow, Real.zero_rpow (by rw [hβv]; linarith), sub_zero, hβv]
  have : α + ((d : ℝ) - 2) + 1 = (d : ℝ) + α - 1 := by ring
  rw [this]
  ring

lemma momR (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) :
    ∫ U, (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2) ^ α
      ∂(haarProb (⊤ : Subgroup (unitaryGroup (Fin d) ℂ))) = ((d : ℝ) - 1) / ((d : ℝ) + α - 1) := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · have hd1 : d = 1 := by omega
    subst hd1
    have hz : ∀ U : unitaryGroup (Fin 1) ℂ,
        (1 - ‖(U : Matrix (Fin 1) (Fin 1) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2) ^ α = 0 := by
      intro U
      have hc := col_unit U ⟨0, by omega⟩
      unfold dotProduct at hc
      rw [Fin.sum_univ_one] at hc
      have hn : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩‖ ^ 2 = 1 := by
        have := congrArg Complex.re hc
        simp only [Pi.star_apply, Complex.star_def, Complex.one_re] at this
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
        exact_mod_cast this
      rw [hn, sub_self, Real.zero_rpow hα.ne']
    simp only [hz, integral_zero]
    norm_num
  · rw [cont_eq h2 (fun y => y ^ α) (Real.continuous_rpow_const hα.le).continuousOn]
    exact Lam_rpow h2 α hα

lemma thrR (hd : 1 ≤ d) (α : ℝ) (hα : 1 ≤ α) :
    weThresholdR (swapStd d) (localUnitaries d) α (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + α - 1)) ^ α⁻¹ := by
  have hd0 : 0 < d := by omega
  set i0 : Fin d := ⟨0, hd0⟩ with hi0
  set ψ0 : Bip d → ℂ := Pi.single (i0, i0) 1 with hψ0
  have hψ0u : IsUnitVec ψ0 := by
    unfold IsUnitVec dotProduct
    rw [Finset.sum_eq_single (i0, i0)]
    · simp [hψ0]
    · intro b _ hb; simp [hψ0, Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [sep_eq hd0]
  have obs := WitnessExpansion.observation_1 (swapStd d) T3.swapStd_psd (localUnitaries d)
    T3.local_closed ψ0 hψ0u
  have hmem : proj ψ0 ∈ {ρ | ∃ U ∈ localUnitaries d,
      ρ = (U : Matrix (Bip d) (Bip d) ℂ) * proj ψ0 * star (U : Matrix (Bip d) (Bip d) ℂ)} :=
    ⟨1, Subgroup.one_mem _, by simp⟩
  rw [obs.1 α hα (proj ψ0) hmem]
  unfold weNormR
  have hst : IsState (proj ψ0) := state_proj ψ0 hψ0u
  rw [WitnessExpansion.lemma_3 d α (by linarith) (proj ψ0) hst]
  congr 1
  simp only [hψ0, hi0, integrand_eq hd0]
  exact momR hd α (by linarith)

end T12

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    (∀ α : ℝ, 1 ≤ α → weThresholdR (swapStd d) (localUnitaries d) α (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + α - 1)) ^ α⁻¹) ∧
    weThresholdR (swapStd d) (localUnitaries d) 1 (sepStates d) = ((d : ℝ) - 1) / d ∧
    weThresholdR (swapStd d) (localUnitaries d) 2 (sepStates d) =
      Real.sqrt (((d : ℝ) - 1) / ((d : ℝ) + 1)) ∧
    weThresholdR (swapStd d) (localUnitaries d) 3 (sepStates d) =
      (((d : ℝ) - 1) / ((d : ℝ) + 2)) ^ (1 / 3 : ℝ) := by
  have h := fun α hα => T12.thrR hd α hα
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h 1 le_rfl, inv_one, Real.rpow_one]
    congr 1
    ring
  · rw [h 2 (by norm_num), Real.sqrt_eq_rpow]
    congr 1
    · ring_nf
    · norm_num
  · rw [h 3 (by norm_num)]
    congr 1
    · ring_nf
    · norm_num
