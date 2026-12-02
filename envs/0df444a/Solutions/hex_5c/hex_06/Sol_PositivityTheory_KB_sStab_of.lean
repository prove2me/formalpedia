-- Prove2me | solution 1 for PositivityTheory.KB.sStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:48:39.486098+00:00
-- url     : https://prove2.me/submissions/90e3e407-b4f9-4128-8e16-2f827ed38baa

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective
import Definitions.hex_96.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_SStabOf
import Theorems.hex_1b.hex_6d.Thm_PositivityTheory_KB_StabilizationIso_baseChange_bijective
import Theorems.hex_9d.hex_b5.Thm_PositivityTheory_KB_StabilizationIso_isIso_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SChain → SBridge → SStab := by
  intro hC hB R _ _ k n n' h hn
  obtain ⟨θ, hsurj, hker, hnat⟩ := hB k
  have := StabilizationIso.isIso_stab R (k + 1) n (by omega) n' h
  obtain ⟨hinj, hsur⟩ := StabilizationIso.baseChange_bijective (grpHMap (stab R n n' h) (k + 1))
  have hcyc : ∀ z : Chn (GL (Fin n) R) (k + 1), IsCyc z → IsCyc (cmap (stab R n n' h) (k + 1) z) :=
    fun z hz => by
      unfold IsCyc at hz ⊢
      rw [hC.2.1, hz, map_zero]
  refine ⟨fun z hz hb => ?_, fun z' hz' => ?_⟩
  · have e := hnat _ _ (stab R n n' h) ⟨z, LinearMap.mem_ker.2 hz⟩
      ⟨_, LinearMap.mem_ker.2 (hcyc z hz)⟩ rfl
    rw [(hker _ _).2 hb] at e
    refine (hker _ ⟨z, LinearMap.mem_ker.2 hz⟩).1 (hinj ?_)
    rw [← e, map_zero]
  · obtain ⟨y, hy⟩ := hsur (θ _ ⟨z', LinearMap.mem_ker.2 hz'⟩)
    obtain ⟨w, rfl⟩ := hsurj _ y
    refine ⟨w.1, LinearMap.mem_ker.1 w.2, ?_⟩
    have e := hnat _ _ (stab R n n' h) w ⟨_, LinearMap.mem_ker.2 (hcyc w.1 (LinearMap.mem_ker.1 w.2))⟩ rfl
    exact (hker _ (⟨_, LinearMap.mem_ker.2 (hcyc w.1 (LinearMap.mem_ker.1 w.2))⟩ -
      ⟨z', LinearMap.mem_ker.2 hz'⟩)).1 (by rw [map_sub, e, hy, sub_self])
end PositivityTheory.KB
