-- Prove2me | solution 1 for GlobalTheory.DefU.AutSub.isIrreducible_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:29:39.433417+00:00
-- url     : https://prove2.me/submissions/f0cbfd1d-6d37-4755-b42f-9af47c82d3c9

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.DefU.AutSub
variable (π π' : AutSub E n)
namespace GlobalTheory.DefU.AutSub
theorem _root_.solution : π.rep.IsIrreducible := by
  refine (CuspRep.isIrreducible_iff _).2 ⟨Submodule.nontrivial_iff_ne_bot.2 π.isAut.ne_bot, fun W hW => ?_⟩
  have hi := Submodule.map_injective_of_injective π.V.injective_subtype
  refine (π.isAut.irred (W.map π.V.subtype) (Submodule.map_subtype_le _ _) ?_).imp
    (fun h => hi (h.trans (Submodule.map_bot _).symm)) fun h => hi (h.trans (Submodule.map_subtype_top _).symm)
  rintro x _ ⟨φ, hφ, rfl⟩
  exact ⟨_, hW x φ hφ, rfl⟩
end GlobalTheory.DefU.AutSub
