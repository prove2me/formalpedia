-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.leviEigenvector_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:53:21.176549+00:00
-- url     : https://prove2.me/submissions/0db0dc3f-f068-448b-a811-7a0c72637188

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_2c.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_LeviEigenvectorMembership
import Theorems.hex_7b.hex_9c.Thm_UpperTheory_TNZ_Grp_LeviEigenvectorMembership_levi_eigenvector_of_conditions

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
namespace UpperTheory.TNZ.Grp
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} (G : Grp k n) : NonzeroLeviEigenvectorExists G :=
  fun hcb hccB hΔU hΔM hJone hJmul hJinv hlM hlB hKC =>
    LeviEigenvectorMembership.levi_eigenvector_of_conditions G hcb hccB hΔU hΔM hJone hJmul hJinv hlM hlB hKC
end UpperTheory.TNZ.Grp
