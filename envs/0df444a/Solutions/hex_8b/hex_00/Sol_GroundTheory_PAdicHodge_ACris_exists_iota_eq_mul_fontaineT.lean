-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_iota_eq_mul_fontaineT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:36:29.557352+00:00
-- url     : https://prove2.me/submissions/32e87ace-26bf-4370-a94b-d0656ac0d05a

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_ec.hex_b0.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_algebraMap_mul_pow_of_phiPlus_eq
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_77.hex_d4.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_fontaineT
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {D : ACris ℂ_[p] p} (hφ : phi ℂ_[p] p D = (p : ACris ℂ_[p] p) * D)
    (hθ : theta ℂ_[p] p D = 0) :
    ∃ q : ℚ_[p], iota ℂ_[p] p D =
      algebraMap ℚ_[p] (BDeRhamPlus (normInteger ℂ_[p]) p) q * fontaineT (epsilon p) (untilt_epsilon) := by
  set y := algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) D with hy
  have hφy : phiPlus ℂ_[p] p y = (p : BCrisPlus ℂ_[p] p) ^ 1 * y := by
    rw [hy, phiPlus_algebraMap, hφ, pow_one, map_mul, map_natCast]
  have hιy : iotaPlus ℂ_[p] p y ∈ Ideal.span {fontaineT (epsilon p) (untilt_epsilon) ^ 1} := by
    rw [hy, iotaPlus_algebraMap, pow_one, ← maximalIdeal_eq_span_fontaineT untilt_epsilon
      untilt_frobeniusEquiv_symm_epsilon_ne_one, IsPerfectoidField.maximalIdeal_bDeRhamPlus,
      RingHom.mem_ker, thetaField_iota, hθ]
    rfl
  obtain ⟨q, hq⟩ := exists_eq_algebraMap_mul_pow_of_phiPlus_eq untilt_epsilon
    untilt_frobeniusEquiv_symm_epsilon_ne_one 1 hφy hιy
  refine ⟨q, ?_⟩
  have h := congrArg (iotaPlus ℂ_[p] p) hq
  rw [hy, iotaPlus_algebraMap, pow_one, map_mul, iotaPlus_algebraMap_padic] at h
  rw [h, periodTPlus, iotaPlus_algebraMap, iota_periodT]
end GroundTheory.PAdicHodge.ACris
