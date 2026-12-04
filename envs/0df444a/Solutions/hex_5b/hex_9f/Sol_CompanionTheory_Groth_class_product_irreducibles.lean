-- Prove2me | solution 1 for CompanionTheory.Groth.class_product_irreducibles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:28:34.483182+00:00
-- url     : https://prove2.me/submissions/6c79360f-d649-4aef-9d78-7e6530b60126

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_40.hex_40.Thm_CompanionTheory_Groth_mulR_sg_sg
import Theorems.hex_c3.hex_fc.Thm_CompanionTheory_Groth_class_irreducible_basis
import Theorems.hex_5c.hex_4b.Thm_CompanionTheory_Groth_class_congr_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace CompanionTheory.Groth
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
    (s₁ : IsSmooth π₁) (i₁ : π₁.IsIrreducible) (s₂ : IsSmooth π₂) (i₂ : π₂.IsIrreducible) :
    cl0 (prod₂ π₁ π₂) = mulR (cl0 π₁) (cl0 π₂) := by
  rw [class_irreducible_basis π₁ s₁ i₁, class_irreducible_basis π₂ s₂ i₂, mulR_sg_sg]
  exact class_congr_equiv (prod₂Equiv (IrrGL.equivOf π₁ s₁ i₁) (IrrGL.equivOf π₂ s₂ i₂))
end CompanionTheory.Groth
