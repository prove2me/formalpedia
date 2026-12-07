-- Prove2me | solution 1 for GlobalTheory.IndLineGL.MidColumn.detPair_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:12.545085+00:00
-- url     : https://prove2.me/submissions/789d1c81-e445-4a70-ba4a-e2434fcddd74

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_25.hex_c7.Thm_GlobalTheory_IndLineGL_CellTorus_extTensor_detRep_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.MidColumn
theorem _root_.solution (a a' : ℕ) (α₀ β₀ : kˣ →* ℂˣ) (x : Levi k (Two (Fin a) (Fin a'))) (v : ℂ ⊗[ℂ] ℂ) :
    detPair k a a' α₀ β₀ x v =
      ((α₀ (Matrix.GeneralLinearGroup.det (x false)) * β₀ (Matrix.GeneralLinearGroup.det (x true)) : ℂˣ) : ℂ) • v :=
  CellTorus.extTensor_detRep_apply α₀ β₀ _ v
end GlobalTheory.IndLineGL.MidColumn
