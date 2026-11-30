-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.BlockGAt.blockAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:42.134537+00:00
-- url     : https://prove2.me/submissions/c9a0b8bb-d552-467e-81e5-091e852561b3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Theorems.hex_51.hex_2d.Thm_Formalism_MainNotions_JumpSetsAlt_crysRepE_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}
namespace Formalism.MainNotions.JumpSetsAlt
namespace BlockGAt
theorem _root_.solution {X : Prov D} {l : ℕ} [Fact l.Prime] {h : ℕ} {sh : D.what₂.Tau → ShapeData} {rm : ResRep D l}
    (H : BlockGAt X l h sh rm) : BlockAt X l h sh rm := by
  obtain ⟨rb, ch, sB, himg, hch, hrm⟩ := H
  intro w hw
  refine ⟨rb.comp (DecW D w).subtype, fun s g => ch s g, sB, fun σ _ => himg σ,
    fun s => crysRepE_res (hch s) w hw, fun g => ?_⟩
  rw [hrm, Pi.mul_apply, Finset.prod_apply]
  rfl
end BlockGAt
end Formalism.MainNotions.JumpSetsAlt
