-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cubic_factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:34.77692+00:00
-- url     : https://prove2.me/submissions/8147b227-57e6-48cd-8faf-d6fb7be6365c

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_0a.hex_24.Thm_Formalism_MainNotions_BridgeLemma_finprod_typedPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable (D : D7)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) :
    0 ≤ UnitaryVolumeMass.f3 D ∧ UnitaryVolumeMass.f3 D ≤ Real.exp (3 * (D.R.f : ℝ)) := by
  unfold UnitaryVolumeMass.f3
  rw [finprod_typedPl D h0 h1 (fun q => 1 + 3 / q)]
  have key : ∀ j : Fin 2, 0 ≤ 1 + 3 / (D.host.g j : ℝ) ∧ 1 + 3 / (D.host.g j : ℝ) ≤ Real.exp (3 / 2) := by
    intro j
    have hg : (2 : ℝ) ≤ (D.host.g j : ℝ) := by exact_mod_cast (D.host.g_prime j).two_le
    have h3 : 3 / (D.host.g j : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hp : 0 ≤ 3 / (D.host.g j : ℝ) := by positivity
    refine ⟨by linarith, ?_⟩
    have := Real.add_one_le_exp (3 / 2 : ℝ)
    linarith
  refine ⟨mul_nonneg (pow_nonneg (key 0).1 _) (pow_nonneg (key 1).1 _), ?_⟩
  calc (1 + 3 / (D.host.g 0 : ℝ)) ^ D.R.f * (1 + 3 / (D.host.g 1 : ℝ)) ^ D.R.f
      ≤ Real.exp (3 / 2) ^ D.R.f * Real.exp (3 / 2) ^ D.R.f :=
        mul_le_mul (pow_le_pow_left₀ (key 0).1 (key 0).2 _) (pow_le_pow_left₀ (key 1).1 (key 1).2 _)
          (pow_nonneg (key 1).1 _) (by positivity)
    _ = Real.exp (3 * (D.R.f : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
end Formalism.MainNotions.BridgeLemma
