-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.La_round
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:22:09.268812+00:00
-- url     : https://prove2.me/submissions/ab28772c-a761-4e96-a751-262703ddf48c

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Theorems.hex_85.hex_f8.Thm_Formalism_MainNotions_flipOneThree_Pf_log_round

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} (hK : K.Pos) {CH : ℝ} {X : Dat} (B : Base K CH X) :
    LaI K.C₀ X.N₁ X.ar ≤ LaI K.C₀ X.N₁ X.a ∧ LaI K.C₀ X.N₁ X.a ≤ 2 * LaI K.C₀ X.N₁ X.ar ∧
      LaI K.C₀ X.N₁ X.a * Real.log X.a ≤ 2 * (LaI K.C₀ X.N₁ X.ar * Real.log X.ar) := by
  obtain ⟨h1, h2⟩ := log_round B
  have hl := B.hlog1
  have hC0 : 0 < K.C₀ := hK.1
  have hcn : 0 ≤ K.C₀ * (X.N₁ : ℝ) ^ 2 := by positivity
  unfold LaI
  refine ⟨mul_le_mul_of_nonneg_left h1 hcn, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : Real.log X.a ≤ 2 * Real.log X.ar) hcn
    linarith
  · have hsq : Real.log X.a * Real.log X.a ≤ 2 * (Real.log X.ar * Real.log X.ar) := by
      have a1 : Real.log X.a ≤ (1 + 1 / 200) * Real.log X.ar := by linarith
      have a0 : 0 ≤ Real.log X.a := by linarith
      have a2 := mul_le_mul a1 a1 a0 (by linarith)
      have a3 : 0 ≤ Real.log X.ar * Real.log X.ar := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hsq hcn
    calc K.C₀ * (X.N₁ : ℝ) ^ 2 * Real.log X.a * Real.log X.a
        = K.C₀ * (X.N₁ : ℝ) ^ 2 * (Real.log X.a * Real.log X.a) := by ring
      _ ≤ K.C₀ * (X.N₁ : ℝ) ^ 2 * (2 * (Real.log X.ar * Real.log X.ar)) := this
      _ = _ := by ring
end Formalism.MainNotions.flipOneThree.Pf
