-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.places_of_discr_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:53.697345+00:00
-- url     : https://prove2.me/submissions/9cd3b94e-15e9-466f-b9b9-865dfd69f106

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_32.hex_6e.Thm_GroundTheory_Global_Quadratic_nrRealPlaces_add_two_mul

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
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hd : discr K < 0) : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have h2 := nrRealPlaces_add_two_mul K
  have hs := sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hd] at hs
  rcases (by omega : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1) with h | h
  · rw [h, pow_zero] at hs
    norm_num at hs
  · omega
end GroundTheory.Global.Quadratic
