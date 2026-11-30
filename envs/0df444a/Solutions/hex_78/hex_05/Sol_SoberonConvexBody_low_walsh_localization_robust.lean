-- Prove2me | solution 1 for SoberonConvexBody.low_walsh_localization_robust
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:24.960082+00:00
-- url     : https://prove2.me/submissions/781a9307-34cc-4bc6-8496-25dbea76cddd

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_12.hex_e3.Thm_SoberonConvexBody_RadialLocalization_robust_localization


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau A : ℝ) (hA : 0 ≤ A) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          |walsh (radialMeasure tau eps) c I| ≤ A * eps^2) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          (∀ i, |c.offset i| ≤ C * |eps|) ∧
          (∀ i, ‖c.normal i - q i‖ ≤ C * |eps|) := by
  exact RadialLocalization.robust_localization tau A hA
end SoberonConvexBody
