-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_Jone.inPow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:32:14.309506+00:00
-- url     : https://prove2.me/submissions/ab0d1957-09e0-4229-95cc-531c3bdad8f9

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_f9.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PJone
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Jone
namespace UpperTheory.TNZ.Grp.P_Jone
theorem _root_.solution (c : ℕ) : InPow c (0 : k) :=
  ⟨0, zero_mem _, map_zero _⟩
end UpperTheory.TNZ.Grp.P_Jone
