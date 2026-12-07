-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.sqrtDiscr_not_mem_of_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:14.579492+00:00
-- url     : https://prove2.me/submissions/d4e405d9-835c-4009-9aef-7bab632fb249

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_ec.hex_87.Thm_GroundTheory_Global_Quadratic_intCast_mem_iff
import Theorems.hex_0e.hex_e4.Thm_P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3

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
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (h : ¬ (prime v : ℤ) ∣ discr K) : sqrtDiscr K ∉ w.asIdeal :=
  fun hm ↦ h ((intCast_mem_iff K v w _).1 (sqrtDiscr_sq' K ▸ w.asIdeal.pow_mem_of_mem hm 2 two_pos))
end GroundTheory.Global.Quadratic
