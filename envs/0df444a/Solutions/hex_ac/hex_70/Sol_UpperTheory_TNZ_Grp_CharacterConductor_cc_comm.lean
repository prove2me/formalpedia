-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.CharacterConductor.cc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:58:23.768758+00:00
-- url     : https://prove2.me/submissions/d1e5f40c-1fe1-407c-bc6a-c4be524081e7

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_b7.hex_7f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductor
import Theorems.hex_fd.hex_ca.Thm_UpperTheory_TNZ_Grp_CharacterConductor_cond_eq
import Theorems.hex_69.hex_41.Thm_UpperTheory_TNZ_Grp_CharacterConductor_CS_inv
import Theorems.hex_0f.hex_8a.Thm_UpperTheory_TNZ_Grp_CharacterConductor_res_div_swap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_11.hex_fc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_HostTie_cond_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.CharacterConductor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace UpperTheory.TNZ.Grp.CharacterConductor
theorem _root_.solution {s : ℕ} (μ : Fin s → kˣ →* ℂˣ) (a b : Fin s) : cc μ a b = cc μ b a := by
  unfold cc
  rw [res_div_swap μ a b, cond_eq, cond_eq, CS_inv]
end UpperTheory.TNZ.Grp.CharacterConductor
