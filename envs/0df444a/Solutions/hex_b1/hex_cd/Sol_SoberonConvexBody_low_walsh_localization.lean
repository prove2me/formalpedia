-- Prove2me | solution 1 for SoberonConvexBody.low_walsh_localization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:15:14.275151+00:00
-- url     : https://prove2.me/submissions/97fad3b0-f6e8-48dd-89ac-1b93b6b99ead

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_78.hex_05.Thm_SoberonConvexBody_low_walsh_localization_robust

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (radialMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          (∀ i, |c.offset i| ≤ C * |eps|) ∧
          (∀ i, ‖c.normal i - q i‖ ≤ C * |eps|) := by
  rcases low_walsh_localization_robust tau 0 (le_refl 0) with
    ⟨eps0, C, heps0, hC, hloc⟩
  refine ⟨eps0, C, heps0, hC, ?_⟩
  intro eps c heps hunit hzero
  apply hloc eps c heps hunit
  intro I hI hcard
  rw [hzero I hI hcard, abs_zero, zero_mul]
end SoberonConvexBody
