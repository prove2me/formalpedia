-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dT_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:13:40.307936+00:00
-- url     : https://prove2.me/submissions/2d782cd3-a183-49f2-8446-94450e3c3a32

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (c : K₁) (G : Module.Dual K₁ V₁) : dT φK Ψ hΨ (c • G) = φK c • dT φK Ψ hΨ G := by
  ext v
  show φK ((c • G) (Ψ.symm v)) = φK c • φK (G (Ψ.symm v))
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
end Formalism.MainNotions.flipOneThree.Pf
