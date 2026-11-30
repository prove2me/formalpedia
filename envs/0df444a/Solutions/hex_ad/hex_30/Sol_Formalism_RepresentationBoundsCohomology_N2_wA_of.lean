-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.wA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:42:24.876463+00:00
-- url     : https://prove2.me/submissions/2aa0a9fa-2165-4beb-a5ce-ea1e12f85f44

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (h1 : Stat1) : StatWA := by
  intro ℓ _ hℓ A _ _ G D _ _ _ _ P H hgen hk
  suffices hnum : ((H : ℝ) - ((0 : ℕ) : ℝ)) * ℓ / ((ℓ : ℝ) - 1) ^ 2 + cW ℓ H ≤ (eWA ℓ H : ℝ) by
    simpa using h1 ℓ hℓ A G D P H H (eWA ℓ H) 0 hgen le_rfl hk hnum
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hlog : 0 ≤ Real.logb ℓ ((H : ℝ) + 1) := Real.logb_nonneg hl (by linarith)
  have hc : (cW ℓ H : ℝ) < 1 + Real.logb ℓ ((H : ℝ) + 1) + 1 := by
    unfold cW
    exact Nat.ceil_lt_add_one (by linarith)
  have hq : 0 ≤ (H : ℝ) * ℓ / ((ℓ : ℝ) - 1) ^ 2 := div_nonneg (mul_nonneg hH (by linarith)) (sq_nonneg _)
  have hf : (H : ℝ) * ℓ / ((ℓ : ℝ) - 1) ^ 2 + 3 + Real.logb ℓ ((H : ℝ) + 1) < (eWA ℓ H : ℝ) + 1 := by
    unfold eWA
    exact Nat.lt_floor_add_one _
  simp only [Nat.cast_zero, sub_zero]
  linarith
end Formalism.RepresentationBoundsCohomology.N2
