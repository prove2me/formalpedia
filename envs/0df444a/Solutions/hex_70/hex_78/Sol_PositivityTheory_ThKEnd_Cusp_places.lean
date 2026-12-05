-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:30.715361+00:00
-- url     : https://prove2.me/submissions/66cc8ef1-1127-47cf-b52b-dbe1dd852a38

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_b1.hex_78.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_PlaContinuous
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_9f.hex_fd.Thm_GlobalTheory_LFun_complMap_mem
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_Orb_exists_split_place_notMem
import Theorems.hex_34.hex_20.Thm_PositivityTheory_ThKEnd_Cusp_pla_continuous
import Theorems.hex_99.hex_c1.Thm_PositivityTheory_ThKEnd_Cusp_pla_int
import Theorems.hex_c9.hex_e9.Thm_PositivityTheory_ThKEnd_Cusp_pla_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : Places := by
  intro F E _ _ _ _ _ σ h
  refine ⟨pla_continuous, fun z => (pla_int z).mono fun v hv t => (pla_le_one_iff _).2 (hv t), fun χ T hχ v hv t x hx => ?_,
    fun hf => ?_⟩
  · refine hχ (splitPrime t) (fun hm => hv (splitPrime_under t ▸ hm)) _ ?_
    have h1 : Valued.v (complMap (splitPrime_under t) (x : Fv F v)) ≤ 1 := complMap_mem _ ((pla_le_one_iff _).1 hx.le)
    have h2 : Valued.v (complMap (splitPrime_under t) ((x : Fv F v)⁻¹)) ≤ 1 :=
      complMap_mem _ ((pla_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one]))
    have h3 : Valued.v (complMap (splitPrime_under t) (x : Fv F v)) ≠ 0 := by simp
    rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h3)] at h2
    exact le_antisymm h1 h2
  · obtain ⟨v, hv, hn⟩ := GlobalTheory.Orb.exists_split_place_notMem h hf.toFinset
    exact hv (hf.mem_toFinset.2 hn)
