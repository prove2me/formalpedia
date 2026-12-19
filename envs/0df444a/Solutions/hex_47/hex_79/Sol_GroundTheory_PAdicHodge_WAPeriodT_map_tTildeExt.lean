-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.map_tTildeExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:26:37.2297+00:00
-- url     : https://prove2.me/submissions/e24bdefd-d036-41c0-80f0-7f9fd55f44b5

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_7b.hex_4a.Thm_GroundTheory_PAdicHodge_WAPeriodT_map_logCoeff
import Theorems.hex_9e.hex_a3.Thm_GroundTheory_PAdicHodge_WAPeriodT_tTildeExt_eq_sum
import Theorems.hex_18.hex_ce.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_eq_zero_of_forall_mem_maximalIdeal_pow
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_17.hex_11.Thm_GroundTheory_PAdicHodge_logOnePlus_sub_sum_mem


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (g : (𝓣).RobbaExt ρ →+* 𝔹) (ψ : 𝔸 →+* 𝔸)
    (hg : ∀ a, g (awayToExt p ρ a) = toBDeRhamPlus (normInteger ℂ_[p]) p (ψ a))
    (hw : toBDeRhamPlus (normInteger ℂ_[p]) p (ψ (muA p ε)) ∈ 𝔪) :
    g (tTildeExt p ε ρ) = logOnePlus 𝔪 _ hw := by
  set w := toBDeRhamPlus (normInteger ℂ_[p]) p (ψ (muA p ε)) with hwdef
  rw [← sub_eq_zero]
  refine IsPerfectoidField.eq_zero_of_forall_mem_maximalIdeal_pow fun n => ?_
  refine Ideal.pow_le_pow_right (Nat.le_succ n) ?_
  have hsum : g (awayToExt p ρ (∑ i ∈ Finset.range n, logCoeff p (i + 1) * muA p ε ^ (i + 1))) =
      ∑ i ∈ Finset.Ico 1 (n + 1), algebraMap ℚ 𝔹 ((-1) ^ (i + 1) / i) * w ^ i := by
    rw [hg, map_sum, map_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← RingHom.comp_apply (toBDeRhamPlus (normInteger ℂ_[p]) p) ψ,
      map_logCoeff _ (Nat.succ_ne_zero i), add_comm 1 i]
  have h1 := logOnePlus_sub_sum_mem hw (n + 1)
  have h2 : g (awayToExt p ρ (muA p ε)) ^ (n + 1) * g (logTail p ρ (muA p ε) (n + 1)) ∈ 𝔪 ^ (n + 1) := by
    rw [hg]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw _)
  have e : g (tTildeExt p ε ρ) - logOnePlus 𝔪 w hw =
      g (awayToExt p ρ (muA p ε)) ^ (n + 1) * g (logTail p ρ (muA p ε) (n + 1)) -
        (logOnePlus 𝔪 w hw - ∑ i ∈ Finset.Ico 1 (n + 1), algebraMap ℚ 𝔹 ((-1) ^ (i + 1) / i) * w ^ i) := by
    rw [tTildeExt_eq_sum hε hζ ρ n, map_add, map_mul, map_pow, hsum]
    ring
  rw [e]
  exact sub_mem h2 h1
end GroundTheory.PAdicHodge.WAPeriodT
