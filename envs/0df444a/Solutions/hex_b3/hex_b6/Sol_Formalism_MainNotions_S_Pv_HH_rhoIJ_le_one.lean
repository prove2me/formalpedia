-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.rhoIJ_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:41:06.336383+00:00
-- url     : https://prove2.me/submissions/8227abcf-aa97-4b08-9145-f409637480ca

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
import Theorems.hex_d1.hex_97.Thm_Formalism_MainNotions_S_Pv_HH_rhoF_le_one
import Theorems.hex_0a.hex_0d.Thm_P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {j : ℕ} (I J : Fin j ↪o Fin (D.R.rS + 1)) : rhoIJ D I J ≤ 1 :=
  Finset.prod_le_one (fun a _ => (mul_pos (rhoF_pos' D _) (rhoF_pos' D _)).le)
    (fun a _ => mul_le_one₀ (rhoF_le_one D _) (rhoF_pos' D _).le (rhoF_le_one D _))
end Formalism.MainNotions.S.Pv.HH
