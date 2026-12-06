-- Prove2me | solution 1 for GroundTheory.Global.chebotarevSet_eq_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:27:59.616466+00:00
-- url     : https://prove2.me/submissions/260ef306-b3c8-4b0f-b7f3-a4acff06e5c2

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Theorems.hex_f3.hex_74.Thm_GroundTheory_Global_isConj_arithFrobAt_of_liesOver
import Theorems.hex_01.hex_53.Thm_GroundTheory_Global_chebotarevSet_mono
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (C : Set Gal(L/K)) (σ : Gal(L/K)) :
    chebotarevSet C = chebotarevSet (C ∩ {τ | IsConj σ τ}) ∪
      chebotarevSet (C \ {τ | IsConj σ τ}) := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (union_subset (chebotarevSet_mono inter_subset_left) (chebotarevSet_mono sdiff_subset))
  obtain ⟨⟨w1, hw1⟩⟩ := nonempty_placesOver L v
  by_cases h : IsConj σ (arithFrobAt (𝓞 K) Gal(L/K) w1.asIdeal)
  · refine Or.inl fun w hw ↦ ⟨(hv w hw).1, (hv w hw).2, ?_⟩
    exact h.trans (isConj_arithFrobAt_of_liesOver w1 w hw1 hw)
  · refine Or.inr fun w hw ↦ ⟨(hv w hw).1, (hv w hw).2, fun h' ↦ h ?_⟩
    exact h'.trans (isConj_arithFrobAt_of_liesOver w w1 hw hw1)
end GroundTheory.Global
