-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:28.333419+00:00
-- url     : https://prove2.me/submissions/7199ef2c-5cc0-4b26-992b-cdfa60f1a82d

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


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
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (x : K) : conj K (conj K x) = x := by
  have h := mul_self_eq_one_of_card_eq_two (card_gal K) (conj K)
  rw [← AlgEquiv.mul_apply, h, AlgEquiv.one_apply]
end GroundTheory.Global.Quadratic
