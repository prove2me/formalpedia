-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_acrisToAnn_pos_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:41.383887+00:00
-- url     : https://prove2.me/submissions/ed328db4-d6b3-4ff2-a8d7-7d3550855d50

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le
import Theorems.hex_1b.hex_c5.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_acrisToAnn_sub_le
import Theorems.hex_bc.hex_da.Thm_GroundTheory_PAdicHodge_WittTilt_exists_lower_bound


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
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable (hσ : (p : ℝ)⁻¹ ≤ σ0)
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {a : ACris ℂ_[p] p} (ha : a ≠ 0) :
    0 < (𝓣).annNorm ρ0 (radInvP hσ) (annIn ρ0 (radInvP hσ)) (acrisToAnn (le_refl _) a) := by
  obtain ⟨B, N₀, hB, hbound⟩ := exists_lower_bound (K := ℂ_[p]) ha
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hB hp1
  set N := max N₀ n
  have hpN : ((p : ℝ)⁻¹) ^ N < B :=
    (pow_le_pow_of_le_one hp0.le hp1.le (le_max_right _ _)).trans_lt hn
  set c := acrisApprox a N
  have h1 : B < gn ℂ_[p] p ‖(p : ℂ_[p])‖ (c : 𝔸) := hbound N (le_max_left _ _) c (acrisApprox_spec a N)
  rw [norm_natCast_p] at h1
  have h2 := annNorm_acrisToAnn_sub_le (le_refl ((radInvP hσ : Set.Ioc (0 : ℝ) ρ0) : ℝ)) a
    (acrisApprox_spec a N) (annIn ρ0 (radInvP hσ))
  have h3 : (𝓣).annNorm ρ0 (radInvP hσ) (annIn ρ0 (radInvP hσ)) (awayToAnn ρ0 (radInvP hσ) (c : 𝔸)) =
      gn ℂ_[p] p (p : ℝ)⁻¹ (c : 𝔸) := annNorm_awayToAnn _ _
  have h4 := (𝓣).annNorm_sub_le (annIn ρ0 (radInvP hσ)) (acrisToAnn (le_refl _) a)
    (acrisToAnn (le_refl _) a - awayToAnn ρ0 (radInvP hσ) (c : 𝔸))
  rw [sub_sub_cancel, h3] at h4
  have h2' : (𝓣).annNorm ρ0 (radInvP hσ) (annIn ρ0 (radInvP hσ))
      (acrisToAnn (le_refl _) a - awayToAnn ρ0 (radInvP hσ) (c : 𝔸)) < B := h2.trans_lt hpN
  rcases le_max_iff.1 h4 with h | h
  · linarith
  · linarith
end GroundTheory.PAdicHodge.WAFrac
