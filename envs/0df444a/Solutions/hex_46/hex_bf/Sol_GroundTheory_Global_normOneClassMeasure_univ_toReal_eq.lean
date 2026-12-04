-- Prove2me | solution 1 for GroundTheory.Global.normOneClassMeasure_univ_toReal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:33.817902+00:00
-- url     : https://prove2.me/submissions/14cd5c47-fedb-4ec1-b44b-a607ebe73f8a

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_e5.hex_78.Thm_GroundTheory_Global_rootNumber_mul_volume
import Theorems.hex_2b.hex_50.Thm_GroundTheory_Global_HeckeCharacter_rootNumber_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)
namespace GroundTheory.Global
theorem _root_.solution :
    (normOneClassMeasure K univ).toReal = Real.sqrt |(discr K : ℝ)| * dedekindZeta_residue K := by
  have h := rootNumber_mul_volume K
  rw [rootNumber_one, one_mul, ofReal_inj] at h
  have ha : 0 < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  rw [← h, Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add ha]
  norm_num
end GroundTheory.Global
