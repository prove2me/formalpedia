-- Prove2me | solution 1 for DiscreteGroups.sglob.DzIso.map_ker_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:55.880022+00:00
-- url     : https://prove2.me/submissions/90141a98-af5a-4b01-bba0-61e95917e721

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSplitPlace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Theorems.hex_0d.hex_c2.Thm_DiscreteGroups_sglob_DzIso_map_mem_KOne
import Theorems.hex_8a.hex_04.Thm_DiscreteGroups_sglob_DzIso_exists_of_mem_KOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Filter Topology GlobalTheory.GLp GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzIso
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime] (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzIso
theorem _root_.solution (n : ℕ) :
    ((red g n).ker.map (inc g n)).map (Matrix.GeneralLinearGroup.map i.toRingHom) =
      KOne (w.adicCompletion E) (Fin n) := by
  ext m
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact map_mem_KOne i hi k (MonoidHom.mem_ker.1 hk)
  · intro hm
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_KOne i hi hm
    exact ⟨_, ⟨k, MonoidHom.mem_ker.2 hk, rfl⟩, rfl⟩
end DiscreteGroups.sglob.DzIso
