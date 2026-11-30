-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cfg_lamH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:23.214795+00:00
-- url     : https://prove2.me/submissions/e8eca10a-f2e5-428e-8d44-1ca6c44af40f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Theorems.hex_09.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_cfg_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (a : Fin (2 * D.R.rS + D.R.k + 1)) :
    (cfgOf D τ).lam (a.1 + 1) = lamSH D.R (D.hc τ) a := by
  show (cfgOf D τ).lam (a.1 + 1) = lamS D.R (D.hc τ) (Fin.cast (dimS_eq D.R) a)
  exact cfg_lam D τ (Fin.cast (dimS_eq D.R) a)
end Formalism.MainNotions.BridgeLemma
