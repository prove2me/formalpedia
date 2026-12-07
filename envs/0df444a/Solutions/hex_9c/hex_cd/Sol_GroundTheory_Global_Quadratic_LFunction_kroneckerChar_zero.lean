-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.LFunction_kroneckerChar_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:58:22.024866+00:00
-- url     : https://prove2.me/submissions/3c9cbb23-8485-4c9a-96cd-1c068d7fd8ec

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Theorems.hex_94.hex_85.Thm_GroundTheory_Global_Quadratic_LFunction_kroneckerChar
import Theorems.hex_49.hex_fb.Thm_GroundTheory_Global_Quadratic_continuedDedekindZeta_eq_mul
import Theorems.hex_5f.hex_6a.Thm_GroundTheory_Global_Quadratic_places_of_discr_neg
import Theorems.hex_33.hex_6f.Thm_GroundTheory_Global_Quadratic_regulator_eq_one_of_card_eq_one
import Theorems.hex_90.hex_1b.Thm_GroundTheory_Global_continuedDedekindZeta_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hd : discr K < 0) :
    DirichletCharacter.LFunction (kroneckerChar K) 0 = 2 * classNumber K / torsionOrder K := by
  obtain ⟨h1, h2⟩ := places_of_discr_neg K hd
  have hR : regulator K = 1 := regulator_eq_one_of_card_eq_one (by omega)
  have hz := continuedDedekindZeta_zero K
  rw [if_pos (by omega), hR, continuedDedekindZeta_eq_mul K zero_ne_one, riemannZeta_zero] at hz
  rw [LFunction_kroneckerChar]
  push_cast at hz
  linear_combination (-2 : ℂ) * hz
end GroundTheory.Global.Quadratic
