-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.lintegral_resQ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:51.677423+00:00
-- url     : https://prove2.me/submissions/4c325660-1560-4e96-9475-11f831ca0776

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_22.hex_fd.Thm_GlobalTheory_AutomorphicL2Unitary_lintegral_quotMeasure
import Theorems.hex_1e.hex_ff.Thm_GlobalTheory_CompanionTheory_CuspTransfer_resQ_mk
import Theorems.hex_0b.hex_96.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_latticeGL
import Theorems.hex_4f.hex_fd.Thm_GlobalTheory_T_fundamental_domain_split_centre_product
import Theorems.hex_e4.hex_7b.Thm_GlobalTheory_T_integral_split_centre_invariant
import Theorems.hex_c7.hex_76.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_quotientMeasure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (ha : 0 < a) (μ : Measure (GA E a)) [μ.IsHaarMeasure] (ν : Measure (normOneGL E a))
    [ν.IsHaarMeasure] (c : ENNReal)
    (hmap : Measure.map (fun p : normOneGL E a × ℝ => splitCentre E a p.2 * (p.1 : GA E a)) (ν.prod volume) = c • μ)
    (φ : GA E a → ℂ) (hc : Continuous φ) (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g)
    (hz : ∀ t g, φ (splitCentre E a t * g) = φ g) :
    ∫⁻ q, ‖resQ φ q‖ₑ ^ 2 ∂(RightCosetSpace.quotientMeasure (rationalGLOne E a) ν) =
      c * ∫⁻ q, ‖descend (latticeGL E a) φ q‖ₑ ^ 2 ∂(GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ) := by
  have hd := GlobalTheory.T.fundamental_domain_split_centre_product E a ha μ
  have hL : LeftInv (latticeGL E a) φ := leftInv_latticeGL hl hz
  rw [RightCosetSpace.lintegral_quotientMeasure, lintegral_quotMeasure hd]
  simp only [resQ_mk hl, hL.descend_mk]
  rw [← GlobalTheory.T.integral_split_centre_invariant E a ha μ ν c hmap φ hc hz, Measure.restrict_smul, lintegral_smul_measure]
  rfl
