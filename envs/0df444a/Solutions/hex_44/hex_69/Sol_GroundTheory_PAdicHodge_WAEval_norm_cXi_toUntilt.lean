-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.norm_cXi_toUntilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:37.876686+00:00
-- url     : https://prove2.me/submissions/9cc077cc-f17c-451d-b6ca-73fe7f48e1c6

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_7e.hex_28.Thm_GroundTheory_PAdicHodge_WAEval_norm_cXi_toUntilt_of_isUnit
import Theorems.hex_2b.hex_bf.Thm_GroundTheory_PAdicHodge_WAEval_norm_cXi_toUntilt_teich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.WAEval
theorem _root_.solution (Y : (𝓣).int) :
    ‖cXi p ((𝓣).toUntiltField isPrimOne_xi ((𝓣).toUntilt (xi p) Y))‖ =
      (𝓣).untiltNorm isPrimOne_xi ((𝓣).toUntilt (xi p) Y) := by
  by_cases hq : (𝓣).toUntilt (xi p) Y = 0
  · rw [hq, map_zero, map_zero, norm_zero, ((𝓣).untiltNorm_eq_zero_iff isPrimOne_xi).2 rfl]
  obtain ⟨z, hz0, hz, u, hu, hqu⟩ := (𝓣).exists_teich_mul_unit isPrimOne_xi hq
  rw [(𝓣).untiltNorm_eq isPrimOne_xi hz0 hz hu hqu, hqu, map_mul, map_mul, norm_mul,
    norm_cXi_toUntilt_teich, norm_cXi_toUntilt_of_isUnit hu, mul_one]
end GroundTheory.PAdicHodge.WAEval
