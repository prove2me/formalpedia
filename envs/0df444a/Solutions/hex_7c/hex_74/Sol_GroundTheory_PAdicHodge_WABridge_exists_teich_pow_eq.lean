-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_teich_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:49:52.29848+00:00
-- url     : https://prove2.me/submissions/08bd5380-9728-4464-a897-1755651848f7

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_a5.hex_d1.Thm_GroundTheory_PAdicHodge_WABridge_xiA_mem_ker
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution : ∃ w ∈ ACrisZero ℂ_[p] p,
    algebraMap (AInf ℂ_[p] p) 𝔸 (teichmuller p (pFlat p)) ^ p = (p : 𝔸) * w := by
  have e : teichmuller p (pFlat p) = (p : AInf ℂ_[p] p) - xiA p := by rw [xiA]; ring
  obtain ⟨q, hq⟩ : ((p : AInf ℂ_[p] p) ^ (1 + 1)) ∣ ((p : AInf ℂ_[p] p) - xiA p) ^ p ^ 1 -
      (-xiA p) ^ p ^ 1 :=
    dvd_sub_pow_of_dvd_sub (p := p) (a := (p : AInf ℂ_[p] p) - xiA p) (b := -xiA p) ⟨1, by ring⟩ 1
  refine ⟨(p : 𝔸) * algebraMap _ 𝔸 q + ((-1) ^ p * ((p - 1).factorial : 𝔸)) * dpow p (xiA p), ?_, ?_⟩
  · refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _)
      (Subalgebra.algebraMap_mem _ _)) (Subalgebra.mul_mem _ ?_ (dpow_mem xiA_mem_ker p))
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      (Subalgebra.natCast_mem _ _)
  · have h1 : ((p : AInf ℂ_[p] p) - xiA p) ^ p = (-xiA p) ^ p + (p : AInf ℂ_[p] p) ^ 2 * q := by
      rw [pow_one] at hq; rw [← hq]; ring
    have h2 := factorial_mul_dpow (K := ℂ_[p]) (p := p) p (xiA p)
    have h3 : (p.factorial : 𝔸) = (p : 𝔸) * ((p - 1).factorial : 𝔸) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred hp.out.ne_zero]
    rw [e, ← map_pow, h1, map_add, map_mul, map_pow, map_pow, map_neg, neg_pow, ← h2, h3,
      map_natCast]
    ring
end GroundTheory.PAdicHodge.WABridge
