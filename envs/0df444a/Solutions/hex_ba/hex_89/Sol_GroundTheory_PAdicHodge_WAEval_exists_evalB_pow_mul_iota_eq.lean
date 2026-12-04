-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAEval.exists_evalB_pow_mul_iota_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:27.957493+00:00
-- url     : https://prove2.me/submissions/2a1386c7-bf7d-4f8f-940c-86dcfda57c26

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_4b.hex_80.Thm_GroundTheory_PAdicHodge_WAEval_exists_pow_mul_sub_mem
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
    ∃ y : AInf ℂ_[p] p, evalB ℂ_[p] p (m + 1) ((p : 𝔹) ^ m * iota p hρ w) =
      Ideal.Quotient.mk _ (algebraMap _ 𝔸 y) := by
  obtain ⟨y, hy⟩ := exists_pow_mul_sub_mem hρ m w hw
  refine ⟨y, ?_⟩
  have e : (p : 𝔹) ^ m * iota p hρ w = iota p hρ ((p : (𝓣).RobbaExt ρ) ^ m * w) := by
    rw [map_mul, map_pow, map_natCast]
  rw [e, evalB_iota_eq_mk_iff]
  exact hy
end GroundTheory.PAdicHodge.WAEval
