-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phi_eq_p_mul_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:19:58.905914+00:00
-- url     : https://prove2.me/submissions/3927e6fd-d42f-4b6c-9da1-65fb22c532ee

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_4c.hex_f6.Thm_GroundTheory_PAdicHodge_ACris_exists_phi_eq_p_mul_theta_sub_mem
import Theorems.hex_88.hex_11.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_phi
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_e6.hex_06.Thm_GroundTheory_PAdicHodge_IsAdicSum_mul_left
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (c : 𝒪) :
    ∃ u : ACris ℂ_[p] p, phi ℂ_[p] p u = (p : ACris ℂ_[p] p) * u ∧
      theta ℂ_[p] p u = (p : 𝒪) ^ 2 * c := by
  choose g hgφ hgθ using exists_phi_eq_p_mul_theta_sub_mem (p := p)
  have he : ∀ c, ∃ e : 𝒪, theta ℂ_[p] p (g c) = (p : 𝒪) ^ 2 * c - (p : 𝒪) ^ 3 * e := fun c => by
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (hgθ c)
    exact ⟨-e, by linear_combination -he⟩
  choose e he using he
  set cs : ℕ → 𝒪 := fun j => e^[j] c with hcs
  have hcs1 : ∀ j, e (cs j) = cs (j + 1) := fun j => by
    simp only [hcs, Function.iterate_succ_apply']
  set a : ℕ → ACris ℂ_[p] p := fun j => (p : ACris ℂ_[p] p) ^ j * g (cs j) with ha_def
  have ha : ∀ k, ∃ N, ∀ n, N ≤ n → a n ∈ 𝔭 ^ k := fun k => ⟨k, fun n hn => by
    rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow _ hn))⟩
  obtain ⟨s, hs⟩ := exists_isAdicSum ha
  refine ⟨s, ?_, ?_⟩
  · have h1 := (hs.map (phi ℂ_[p] p) span_p_le_comap_phi).congr
      (b := fun n => (p : ACris ℂ_[p] p) * a n) (fun n => by
        simp only [ha_def]
        rw [map_mul, map_pow, map_natCast, hgφ]
        ring)
    exact h1.unique (hs.mul_left _)
  · have hle : 𝔭 ≤ (Ideal.span {(p : 𝒪)}).comap (theta ℂ_[p] p) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.mem_span_singleton_self _
    have h1 := hs.map (theta ℂ_[p] p) hle
    have htel : ∀ M, ∑ j ∈ Finset.range M, theta ℂ_[p] p (a j) =
        (p : 𝒪) ^ 2 * c - (p : 𝒪) ^ (M + 2) * cs M := by
      intro M
      induction M with
      | zero => simp [hcs]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [ha_def]
        rw [map_mul, map_pow, map_natCast, he, hcs1]
        ring
    have h2 : IsAdicSum (Ideal.span {(p : 𝒪)}) (fun n => theta ℂ_[p] p (a n))
        ((p : 𝒪) ^ 2 * c) := fun k => ⟨k, fun M hM => by
      rw [htel, sub_sub_cancel, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega)))⟩
    exact h1.unique h2
end GroundTheory.PAdicHodge.ACris
