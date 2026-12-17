-- Prove2me | solution 1 for GlobalTheory.T.exists_pos_rat_multiple_of_pos_real_multiple_intForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:22:10.347482+00:00
-- url     : https://prove2.me/submissions/433e8451-5c1c-4680-9b25-3f461e8c46c0

import Mathlib
import Definitions.hex_93.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosRatMultipleOfPosRealMultipleIntForm
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosRatMultipleOfPosRealMultipleIntFormStatement
import Theorems.hex_50.hex_76.Thm_GlobalTheory_posReal_multiple_rat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Type} [AddCommGroup X] (x y : LinearMap.BilinForm ℤ X) (d : ℝ), 0 < d → y ≠ 0 → toReal x = d • toReal y →
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℤ) • x = (b : ℤ) • y := by
  first | exact @GlobalTheory.posReal_multiple_rat | exact GlobalTheory.posReal_multiple_rat | (intros; apply GlobalTheory.posReal_multiple_rat <;> assumption)
end _root_.GlobalTheory.T
