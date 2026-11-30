-- Prove2me | solution 1 for GlobalTheory.RegularisedMaxTwo.regMaxTwo_convexOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:04.103039+00:00
-- url     : https://prove2.me/submissions/eb972708-e40d-4116-99f7-8b606ab93fb9

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Theorems.hex_40.hex_75.Thm_GlobalTheory_RegularisedMaxTwo_rmRho_convexOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section
namespace GlobalTheory.RegularisedMaxTwo
theorem _root_.solution {η : ℝ} (hη : 0 < η) : ConvexOn ℝ Set.univ (regMaxTwo η) := by
  have h2 : 0 < 2 * η := by linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have key := rmRho_convexOn.2 (Set.mem_univ ((x.1 - x.2) / (2 * η)))
    (Set.mem_univ ((y.1 - y.2) / (2 * η))) ha hb hab
  simp only [smul_eq_mul] at key
  have k2 := mul_le_mul_of_nonneg_left key h2.le
  simp only [regMaxTwo, smoothAbs, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd]
  have harg : (a * x.1 + b * y.1 - (a * x.2 + b * y.2)) / (2 * η) =
      a * ((x.1 - x.2) / (2 * η)) + b * ((y.1 - y.2) / (2 * η)) := by
    field_simp; ring
  rw [harg]
  nlinarith [k2]
end GlobalTheory.RegularisedMaxTwo
