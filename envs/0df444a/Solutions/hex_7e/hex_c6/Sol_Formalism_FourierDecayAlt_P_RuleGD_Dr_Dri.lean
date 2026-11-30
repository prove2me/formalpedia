-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.RuleGD.Dr_Dri
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:23:45.863972+00:00
-- url     : https://prove2.me/submissions/0305c01d-f59b-4283-bbcb-7229df4641a5

import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Theorems.hex_d8.hex_96.Thm_Formalism_FourierDecayAlt_P_RuleGD_prod_mul_prod_eq_one
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RuleGD
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Matrix
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.RuleGD
theorem _root_.solution (L : LevelData A r) : L.Dr * L.Dri = 1 :=
  prod_mul_prod_eq_one L.c L.ci L.c_ci (fun i j => fc L (m_ci L i) (m_c L j))
end Formalism.FourierDecayAlt.P.RuleGD
