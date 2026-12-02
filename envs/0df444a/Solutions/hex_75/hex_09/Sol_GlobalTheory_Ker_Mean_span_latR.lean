-- Prove2me | solution 1 for GlobalTheory.Ker.Mean.span_latR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:26:56.548162+00:00
-- url     : https://prove2.me/submissions/ba926cda-39ce-4d15-91c3-498693edd652

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_e4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFn
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledGaussianKernelDiagonalTranslationInvarianStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeanRealTorusNormalisedThetaMulConj
import Theorems.hex_95.hex_d2.Thm_GlobalTheory_Ker_Mean_exists_common
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical Pointwise
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Mean
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} (X : Data E r)
  (idx : Fin g ≃ X.Ψ × Fin r) {n : ℕ}
namespace GlobalTheory.Ker.Mean
theorem _root_.solution (hd : DenseRange (embR X (n := n))) {N : ℕ} (hN : 0 < N) :
    ⊤ ≤ Submodule.span ℝ (latR X n N : Set (WR X n)) := by
  intro v _
  refine (Submodule.closed_of_finiteDimensional _).closure_subset_iff.2 ?_ (hd v)
  rintro _ ⟨y, rfl⟩
  obtain ⟨M, hM, hy⟩ := exists_common X fun k => y k
  have h1 : N • embR X ((M : E) • y) ∈ latR X n N := AddSubgroup.subset_closure ⟨_, hy, rfl⟩
  have h2 := Submodule.smul_mem _ ((N : ℝ) * M)⁻¹ (Submodule.subset_span (R := ℝ) h1)
  rw [embR_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ (by positivity), one_smul] at h2
  exact h2
end GlobalTheory.Ker.Mean
