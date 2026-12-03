-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgQ_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:03.867436+00:00
-- url     : https://prove2.me/submissions/3270df76-6d8c-407d-931e-47dc97c63f90

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_88.hex_36.Thm_Formalism_L2_Col_anti_sub_rho
import Theorems.hex_84.hex_35.Thm_Formalism_L2_Col_RowPar_sgHC_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution : Antitone (of P).sgQ := by
  intro i j hij
  exact anti_sub_rho (of P).sgHC (fun n hn => sgHC_step P hn) hij
end Formalism.L2.Col.RowPar
