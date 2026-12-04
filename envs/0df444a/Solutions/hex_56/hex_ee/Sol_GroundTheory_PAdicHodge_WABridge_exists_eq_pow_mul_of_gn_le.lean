-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_eq_pow_mul_of_gn_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:48.393915+00:00
-- url     : https://prove2.me/submissions/9e211c7e-12d8-467d-86f4-034a5af08cc5

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_7c.hex_74.Thm_GroundTheory_PAdicHodge_WABridge_exists_teich_pow_eq
import Theorems.hex_5c.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_gn_radA_natCast_p
import Theorems.hex_d1.hex_d3.Thm_GroundTheory_PAdicHodge_WABridge_norm_red_le_gn
import Theorems.hex_aa.hex_f8.Thm_GroundTheory_PAdicHodge_WABridge_gn_of_incl_eq_teich
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_b1.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_tail_mem_int
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int
import Theorems.hex_b8.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mul
import Theorems.hex_02.hex_27.Thm_GroundTheory_PAdicHodge_TeichLift_teich_pow
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_77.hex_2f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_sub_le
import Theorems.hex_6a.hex_67.Thm_GroundTheory_PAdicHodge_WittTilt_incl_injective
import Theorems.hex_fc.hex_20.Thm_GroundTheory_PAdicHodge_WittTilt_incl_teichmuller
import Theorems.hex_33.hex_69.Thm_GroundTheory_PAdicHodge_WittTilt_teich_eq
import Theorems.hex_01.hex_4e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_eq_teich_add___mul_tail_16271f5c650a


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
theorem _root_.solution (k : ℕ) : ∀ x : AInf ℂ_[p] p,
    gn ℂ_[p] p (radA p) (algebraMap _ 𝔸 x) ≤ radA p ^ k →
      ∃ c ∈ ACrisZero ℂ_[p] p, algebraMap _ 𝔸 x = (p : 𝔸) ^ k * c := by
  induction k with
  | zero =>
    intro x _
    exact ⟨_, Subalgebra.algebraMap_mem _ x, by rw [pow_zero, one_mul]⟩
  | succ k ih =>
    intro x hx
    obtain ⟨w, hw, hwe⟩ := exists_teich_pow_eq (p := p)
    set a := (𝓣).red (incl ℂ_[p] p x) with ha
    have hv0 : varpi p ≠ 0 := varpi_ne_zero
    have hna : ‖a‖ ≤ ‖varpi p‖ ^ (p * (k + 1)) := by
      rw [norm_varpi, pow_mul]
      exact (norm_red_le_gn x (radA_pos (p := p)) (radA_lt_one (p := p))).trans hx
    set c := a / varpi p ^ (p * (k + 1)) with hc_def
    have hc : ‖c‖ ≤ 1 := by
      rw [hc_def, norm_div, norm_pow]
      exact div_le_one_of_le₀ hna (by positivity)
    have hac : a = varpi p ^ (p * (k + 1)) * c := by
      rw [hc_def, mul_div_cancel₀ _ (pow_ne_zero _ hv0)]
    obtain ⟨u, hu⟩ := (𝓣).teich_mem_int hc
    obtain ⟨x', hx'⟩ := (𝓣).tail_mem_int (⟨x, rfl⟩ : incl ℂ_[p] p x ∈ (𝓣).int)
    obtain ⟨t, ht⟩ : ∃ t, t = teichmuller p (pFlat p) ^ (p * (k + 1)) * u := ⟨_, rfl⟩
    have hteich : incl ℂ_[p] p t = (𝓣).teich a := by
      rw [ht, map_mul, map_pow, incl_teichmuller, hu, hac, (𝓣).teich_mul, (𝓣).teich_pow, teich_eq, teich_eq]
      rfl
    have hdec : x = t + (p : AInf ℂ_[p] p) * x' := by
      apply incl_injective
      rw [map_add, map_mul, hteich, hx', map_natCast]
      exact (𝓣).eq_teich_add_π_mul_tail (incl ℂ_[p] p x)
    have hgt : gn ℂ_[p] p (radA p) (algebraMap _ 𝔸 t) ≤ radA p ^ (k + 1) := by
      rw [gn_of_incl_eq_teich hteich (radA_pos (p := p))]
      exact (norm_red_le_gn x (radA_pos (p := p)) (radA_lt_one (p := p))).trans hx
    have hgx' : gn ℂ_[p] p (radA p) (algebraMap _ 𝔸 x') ≤ radA p ^ k := by
      have e : algebraMap (AInf ℂ_[p] p) 𝔸 ((p : AInf ℂ_[p] p) * x') =
          algebraMap _ 𝔸 x - algebraMap _ 𝔸 t := by
        rw [hdec, map_add]; ring
      have h1 := gn_sub_le (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)) (algebraMap _ 𝔸 x) (algebraMap _ 𝔸 t)
      rw [← e, map_mul, map_natCast, gn_mul (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)), gn_radA_natCast_p]
        at h1
      have h2 := h1.trans (max_le hx hgt)
      rw [pow_succ'] at h2
      exact le_of_mul_le_mul_left h2 (radA_pos (p := p))
    obtain ⟨c', hc', hc'e⟩ := ih x' hgx'
    refine ⟨w ^ (k + 1) * algebraMap _ 𝔸 u + c', Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hw _) (Subalgebra.algebraMap_mem _ u)) hc', ?_⟩
    rw [hdec, map_add, map_mul, hc'e, ht, map_mul, map_pow, pow_mul, hwe, map_natCast]
    ring
end GroundTheory.PAdicHodge.WABridge
