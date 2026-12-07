-- Prove2me | solution 1 for GlobalTheory.ThK.MidJac.isAdmissible_detInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:42.173305+00:00
-- url     : https://prove2.me/submissions/e47cc17f-e6f1-4594-b2e4-897e168f1e31

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_9e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIsAdmissible
import Theorems.hex_bb.hex_46.Thm_GlobalTheory_SmGL_ParIndAdm_isAdmissible_parInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.MidJac
namespace GlobalTheory.ThK.MidJac
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' : ℕ) (α β : kˣ →* ℂˣ), GlobalTheory.PRep.IsAdmissible (GlobalTheory.ThK.MidJac.detInd x x' α β) := by
  intro k _ _ _ _ x x' α β
  exact GlobalTheory.SmGL.ParIndAdm.isAdmissible_parInd _ _
end GlobalTheory.ThK.MidJac
