-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.norm_iteratedFDeriv_dy_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:30.688341+00:00
-- url     : https://prove2.me/submissions/e51e62b5-6c0c-49c9-94ac-2ed0b0490f27

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_63.hex_93.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_norm_sc_le
import Theorems.hex_fb.hex_de.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_dy_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (ρ : ContDiffBump (0 : Z)) (j k : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ k (dy ρ j) z‖ ≤ ‖iteratedFDeriv ℝ k ρ (sc j z)‖ := by
  rw [dy_eq, ContinuousLinearMap.iteratedFDeriv_comp_right (sc j) (ρ.contDiff (n := (k : ℕ∞))) z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin k, ‖(sc j : Z →L[ℝ] Z)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_sc_le j)
  calc ‖iteratedFDeriv ℝ k ρ (sc j z)‖ * ∏ _i : Fin k, ‖(sc j : Z →L[ℝ] Z)‖
      ≤ ‖iteratedFDeriv ℝ k ρ (sc j z)‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = _ := mul_one _
end PositivityTheory.Rg.Rsw.L.LWMaj
