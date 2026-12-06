-- Prove2me | solution 1 for GlobalTheory.DetEqv.BlockForm.pullSB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:46.686486+00:00
-- url     : https://prove2.me/submissions/ec9eefd6-740a-4658-ab6e-17ee05ebc7c8

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
namespace GlobalTheory.DetEqv.BlockForm
theorem _root_.solution {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (F : GlobalTheory.SplitWeil.SB B) (a : A) : (pullSB e F : A → ℂ) a = (F : B → ℂ) (e a) := rfl
end GlobalTheory.DetEqv.BlockForm
