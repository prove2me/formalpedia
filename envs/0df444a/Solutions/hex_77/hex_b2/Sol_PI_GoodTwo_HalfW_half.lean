-- Prove2me | solution 1 for PI.GoodTwo.HalfW.half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:32.197584+00:00
-- url     : https://prove2.me/submissions/b69a0f09-c0d8-4baf-8f2d-53adbe33df00

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Definitions.hex_0d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
import Theorems.hex_35.hex_06.Thm_PI_GoodTwo_HalfW_twist
import Theorems.hex_0b.hex_b3.Thm_PI_GoodTwo_HalfW_norm_three
import Theorems.hex_4c.hex_30.Thm_Formalism_ELL_deuring_model
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_05.hex_0c.Thm_ReciprocityTheory_ChartRestriction_L1_jInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace PI.GoodTwo.HalfW
theorem _root_.solution : Half := by
  intro d L hsq hd hcm ι
  have hd4 : d % 4 = 3 := by omega
  have hj : ‖ι (jInv L)‖ ≤ 1 := ReciprocityTheory.ChartRestriction.L1.jInt d L hsq hd4 hcm 2 ι
  obtain ⟨a, ha, hc4, hΔ⟩ := Formalism.ELL.deuring_model ℂ_[2] norm_three (ι (jInv L)) hj
  have hD : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := Formalism.L2.Th1.F.discNeZero L
  have hΔ0 : (Formalism.ELL.deuring a).Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hΔ
    exact zero_ne_one hΔ
  have hDι : ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2 ≠ 0 := by
    intro h
    apply hD
    apply ι.injective
    simpa [map_sub, map_mul, map_pow, map_ofNat] using h
  have hjD : ι (jInv L) * (ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2) = 1728 * ι L.g₂ ^ 3 := by
    have e : jInv L * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = 1728 * L.g₂ ^ 3 := by
      unfold jInv
      field_simp
    have e' := congrArg ι e
    simpa [map_mul, map_sub, map_pow, map_ofNat] using e'
  have hrel : (Formalism.ELL.deuring a).c₄ ^ 3 * (ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2) =
      1728 * ι L.g₂ ^ 3 * (Formalism.ELL.deuring a).Δ := by
    rw [hc4]
    linear_combination (Formalism.ELL.deuring a).Δ * hjD
  obtain ⟨u, hu, h4, h6⟩ := twist ℂ_[2] (Formalism.ELL.deuring a) (ι L.g₂) (ι L.g₃) hΔ0 hDι hrel
  have hu' : ι.symm u ≠ 0 := by simpa using hu
  have hc : (ι.symm u)⁻¹ ≠ 0 := inv_ne_zero hu'
  have hh := Formalism.L2.Th1.F.homogeneity L (ι.symm u)⁻¹ hc
  refine ⟨(ι.symm u)⁻¹, hc, Formalism.ELL.deuring a, ⟨?_, ?_⟩, ?_⟩
  · rw [h4, hh.2.2.2.2.2.2.2.2.2.1]
    simp
  · rw [h6, hh.2.2.2.2.2.2.2.2.2.2]
    simp
  · refine ⟨by simpa [Formalism.ELL.deuring] using ha, by simp [Formalism.ELL.deuring], by simp [Formalism.ELL.deuring],
      by simp [Formalism.ELL.deuring], by simp [Formalism.ELL.deuring], hΔ⟩
end PI.GoodTwo.HalfW
