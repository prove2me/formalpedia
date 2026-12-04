-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.pow_mul_evalB_iota_mem_latticeQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:05.797507+00:00
-- url     : https://prove2.me/submissions/c393a762-1515-4e65-917c-77a49bc656f2

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_ba.hex_89.Thm_GroundTheory_PAdicHodge_WAEval_exists_evalB_pow_mul_iota_eq
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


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
theorem _root_.solution (hρ : (p : ℝ)⁻¹ < ρ) {w : (𝓣).RobbaExt ρ}
    (hw : (𝓣).extNorm ρ (inversePRadius p hρ) w ≤ 1) (m : ℕ) :
    (p : 𝔸 ⧸ 𝔍 ^ (m + 1)) ^ m * evalB ℂ_[p] p (m + 1) (iota p hρ w) ∈
      ACris.latticeQ ℂ_[p] p (m + 1) := by
  obtain ⟨y, hy⟩ := exists_evalB_pow_mul_iota_eq hρ hw m
  rw [map_mul, map_pow, map_natCast] at hy
  rw [hy]
  exact ⟨y, rfl⟩
end GroundTheory.PAdicHodge.WAEval
