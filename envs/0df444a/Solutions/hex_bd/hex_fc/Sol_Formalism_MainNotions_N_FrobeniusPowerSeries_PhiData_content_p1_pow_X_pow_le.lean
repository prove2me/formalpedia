-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.content_p1_pow_X_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:31.977191+00:00
-- url     : https://prove2.me/submissions/e241bbcd-09ec-4829-b715-58002ea20828

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_9d.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isUnit_eps
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_e3.hex_f2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_content_p1_pow_X_pow_le_general


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (y b : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b) :
    cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b) ≠ ⊤ ∧
    ((cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b)).toNat : ℝ) ≤
      eO (O := O) l * max 0 ((b : ℝ) / l - y + 2 + Real.logb l b) := by
  unfold eO
  exact ContPA.content_p1_pow_X_pow_le_general hϖ P.hl P.hl0 P.isUnit_eps P.hu P.first_partial_unit_eq_exp y b hy hb
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
