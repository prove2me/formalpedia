-- Prove2me | solution 2 for GlobalTheory.CountBridge.count_typed_of_volumeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:15:56.086147+00:00
-- url     : https://prove2.me/submissions/5145f87e-8786-4e57-9550-50db92807a61

import Mathlib
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAutomorphicCountingUnbundledStatement
import Definitions.hex_07.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAutomorphicCountingOfCompactDualVolumeRatStatement
import Definitions.hex_5f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTypedOfVolumeStep
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_T_unitaryAutomorphicCounting_of_compactDualVolumeRatio
import Theorems.hex_92.hex_ca.Thm_GlobalTheory_T_unitaryAutomorphicCounting_unbundled


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.PlaceDegreeData
open GlobalTheory GlobalTheory.CountBridge
namespace GlobalTheory.CountBridge
theorem _root_.solution :
    GlobalTheory.FlagMeas.VolumeStep → ∀ A : ℝ, ∃ (n₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ ∧ ∀ n₁ ≥ n₀, ∀ C ≥ C₀,
      ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.PlaceDegreeData.PointsLemma D n₁ A C (1 / 16) (1 / 16) := by
  intro hV A
  obtain ⟨n₀, C₀, hC₀, hcount⟩ := GlobalTheory.T.unitaryAutomorphicCounting_unbundled (GlobalTheory.T.unitaryAutomorphicCounting_of_compactDualVolumeRatio hV) A
  refine ⟨n₀, C₀, hC₀, fun n₁ hn₁ C hC _D => ?_⟩
  intro I b lam g g₀ e H _ _ _ σ w Hs _ _ _ σs tens μf _ fund R Re h hSet hData
  exact hcount n₁ hn₁ C hC I b lam g g₀ e H σ w Hs σs tens μf fund R Re h hSet hData
end GlobalTheory.CountBridge
