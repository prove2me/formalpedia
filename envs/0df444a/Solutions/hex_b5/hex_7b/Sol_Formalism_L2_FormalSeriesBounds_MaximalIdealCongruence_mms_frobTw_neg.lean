-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_frobTw_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:18.150195+00:00
-- url     : https://prove2.me/submissions/34dcc4b2-8ca5-4d79-bf57-7fa67e5baa11

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Theorems.hex_a6.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_neg
import Theorems.hex_8a.hex_79.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_add_pow
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_neg
import Theorems.hex_22.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_coeff_frobTw
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
private theorem mm_neg_pow_add_lemma_6 {a : C} (ha : V.Ge 0 a) : V.MM ((-a) ^ V.l + a ^ V.l) := by
  have h := mm_neg (mm_add_pow (VF.Ge.neg ha) ha)
  have e : -((-a + a) ^ V.l - (-a) ^ V.l - a ^ V.l) = (-a) ^ V.l + a ^ V.l := by
    rw [show -a + a = 0 by ring, zero_pow V.l_prime.ne_zero]
    ring
  rw [e] at h
  exact h
end MaximalIdealCongruence
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}
namespace Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
theorem _root_.solution {f : MvPowerSeries σ C} (hf : IntS V f) :
    MMS V (frobTw V.l (-f) + frobTw V.l f) := by
  intro μ
  rw [map_add, coeff_frobTw, coeff_frobTw]
  split_ifs
  · rw [map_neg]
    exact mm_neg_pow_add_lemma_6 (hf _)
  · rw [add_zero]
    exact mm_zero
end Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
