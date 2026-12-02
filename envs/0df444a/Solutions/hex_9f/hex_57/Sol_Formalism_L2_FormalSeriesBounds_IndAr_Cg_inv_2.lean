-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:38.204664+00:00
-- url     : https://prove2.me/submissions/e5b27fa1-bce1-41bc-a1e6-186750ffb5b3

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_cc.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_ge_mul_of_nonneg
import Theorems.hex_83.hex_86.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ne_zero_of_v
import Theorems.hex_94.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_nonneg_of_zero
import Theorems.hex_3b.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_inv
import Theorems.hex_4a.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
namespace Cg
theorem _root_.solution {δ : ℝ} {x x' : C} (hx : V.v x = 0) (hx' : V.v x' = 0) (h : Cg V δ x x') : Cg V δ x⁻¹ x'⁻¹ := by
  have hne := ne_zero_of_v hx
  have hne' := ne_zero_of_v hx'
  have e : x⁻¹ - x'⁻¹ = (x' - x) * (x⁻¹ * x'⁻¹) := by field_simp <;> ring
  unfold Cg
  rw [e]
  exact valuation_ge_mul_of_nonneg (Cg.symm h) (valuation_nonneg_of_zero (v_mul (v_inv hx) (v_inv hx')))
end Cg
end Formalism.L2.FormalSeriesBounds.IndAr
