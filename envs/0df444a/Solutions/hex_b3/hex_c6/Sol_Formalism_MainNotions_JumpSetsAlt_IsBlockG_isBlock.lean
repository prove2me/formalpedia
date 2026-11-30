-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.IsBlockG.isBlock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:56.526138+00:00
-- url     : https://prove2.me/submissions/0413311a-a14a-4b00-92c6-cf63a0940815

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Theorems.hex_7b.hex_a6.Thm_Formalism_MainNotions_JumpSetsAlt_BlockGAt_blockAt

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
namespace IsBlockG
theorem _root_.solution {X : Prov D} {l : ℕ} [Fact l.Prime] {h : ℕ} {c : X.Lev l} {mt : Ideal (X.Hk l c)}
    {sh : D.what₂.Tau → ShapeData} (H : IsBlockG X l h c mt sh) : IsBlock X l h c mt sh :=
  ⟨H.1, fun rm hrm => (H.2 rm hrm).blockAt⟩
end IsBlockG
end Formalism.MainNotions.JumpSetsAlt
