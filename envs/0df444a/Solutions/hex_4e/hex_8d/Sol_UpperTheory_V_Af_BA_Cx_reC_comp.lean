-- Prove2me | solution 1 for UpperTheory.V.Af.BA.Cx.reC_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:14:47.552172+00:00
-- url     : https://prove2.me/submissions/056c0280-a57a-48e8-9107-f0c414205c53

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Theorems.hex_86.hex_7c.Thm_UpperTheory_V_Af_BA_PC_ext
import Theorems.hex_12.hex_b7.Thm_UpperTheory_V_Af_BA_Cx_re_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.Af.BA.Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)
namespace UpperTheory.V.Af.BA.Cx
theorem _root_.solution {p q r : ℕ} (f : Fin (p + 1) → Fin (q + 1)) (f' : Fin (q + 1) → Fin (r + 1)) :
    K.reC f' ≫ K.reC f = K.reC (f' ∘ f) :=
  PC_ext fun t => by
    change (K.reC f).hom ((K.reC f').hom _) = _
    rw [reC_single, reC_single, reC_single, re_re]
end UpperTheory.V.Af.BA.Cx
