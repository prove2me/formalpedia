-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:20:49.393823+00:00
-- url     : https://prove2.me/submissions/86fa64da-a5c6-4d95-971f-999a98160510

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_a6.hex_0b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_one
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul
import Theorems.hex_45.hex_d7.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_mul
import Theorems.hex_30.hex_49.Thm_Formalism_MainNotions_G_LatticeSystems_jd_lat
import Theorems.hex_b2.hex_1b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_zero
import Theorems.hex_65.hex_09.Thm_Formalism_MainNotions_G_LatticeSystems_jd_apply
import Theorems.hex_0d.hex_a1.Thm_Formalism_MainNotions_G_LatticeSystems_jd_fmem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (h1 : G.TrivStab) (Hv : G.P.Tup → Submodule G.O G.P.Xsp) (hE : EquivSys G Hv)
    (i : G.comp) (L0 : G.P.Tup) (hL0 : G.P.IsLatTup L0) (ξ : G.P.Xsp) (hξ : ξ ∈ Hv L0) :
    delta G i L0 ξ ∈ G.funMod Hv := by
  rw [jd_fmem]
  intro i'
  by_cases hi : i' = i
  · subst hi
    refine ⟨fun L _ => ?_, fun L hL => ?_, fun γ L => ?_⟩
    · by_cases hex : ∃ γ : (G.lev i').Γ, L = (G.lev i').smul γ L0
      · obtain ⟨γ, rfl⟩ := hex
        rw [jd_apply G h1 i' L0 γ ξ hL0]
        exact hE i' γ L0 hL0 ξ hξ
      · rw [jd_zero G i' L0 ξ i' L (Or.inr hex)]
        exact Submodule.zero_mem _
    · apply jd_zero G i' L0 ξ i' L (Or.inr ?_)
      rintro ⟨γ, rfl⟩
      exact hL (jd_lat (G.lev i') γ L0 hL0)
    · by_cases hex : ∃ γ0 : (G.lev i').Γ, L = (G.lev i').smul γ0 L0
      · obtain ⟨γ0, rfl⟩ := hex
        rw [← jd_smul_mul, jd_apply G h1 i' L0 _ ξ hL0, jd_apply G h1 i' L0 _ ξ hL0, map_mul, Units.val_mul,
          jd_actX_mul, LinearMap.comp_apply, LinearMap.map_smul_of_tower, smul_smul]
      · rw [jd_zero G i' L0 ξ i' L (Or.inr hex), map_zero, smul_zero]
        apply jd_zero G i' L0 ξ i' _ (Or.inr ?_)
        rintro ⟨γ1, h⟩
        apply hex
        refine ⟨γ⁻¹ * γ1, ?_⟩
        rw [jd_smul_mul, ← h, ← jd_smul_mul, inv_mul_cancel, jd_smul_one]
  · have hz : ∀ L, delta G i L0 ξ i' L = 0 := fun L => jd_zero G i L0 ξ i' L (Or.inl hi)
    refine ⟨fun L _ => ?_, fun L _ => hz L, fun γ L => ?_⟩
    · rw [hz L]; exact Submodule.zero_mem _
    · rw [hz, hz, map_zero, smul_zero]
end Formalism.MainNotions.G.LatticeSystems
