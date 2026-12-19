-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annRes_annFrob_acrisToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:13:20.05611+00:00
-- url     : https://prove2.me/submissions/f65855b0-dbc8-4a09-af35-12c150757e1a

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_e3.hex_d2.Thm_GroundTheory_PAdicHodge_WAFrac_annRes_awayToAnn
import Theorems.hex_05.hex_09.Thm_GroundTheory_PAdicHodge_WAFrac_annFrob_awayToAnn
import Theorems.hex_14.hex_43.Thm_GroundTheory_PAdicHodge_WAFrac_phi_sub_mem
import Theorems.hex_f3.hex_e6.Thm_GroundTheory_PAdicHodge_WAFrac_annRadOf_eq_annPowRad
import Theorems.hex_ee.hex_73.Thm_GroundTheory_PAdicHodge_ACris_coe_phiZero
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_9c.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annNorm_annFrob
import Theorems.hex_70.hex_83.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_annRes
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_1b.hex_c5.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_acrisToAnn_sub_le
import Theorems.hex_30.hex_a3.Thm_GroundTheory_PAdicHodge_WAFrac_eq_acrisToAnn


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
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1}
  (h : (ρ1 : ℝ) ≤ (frob ℂ_[p] p).powRadius ρ0) (hs : (((frob ℂ_[p] p).powRad σ0 :
    Set.Ioc (0 : ℝ) ((frob ℂ_[p] p).powRadius ρ0)) : ℝ) ≤ σ1)
  (hσ : (p : ℝ)⁻¹ ≤ σ0) (hσ1 : (p : ℝ)⁻¹ ≤ σ1)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (a : ACris ℂ_[p] p) :
    (𝓣).annRes h hs ((frob ℂ_[p] p).annFrob (acrisToAnn hσ a)) = acrisToAnn hσ1 (phi ℂ_[p] p a) := by
  refine eq_acrisToAnn hσ1 fun N => ⟨phiZero ℂ_[p] p (acrisApprox a N), phi_sub_mem (acrisApprox_spec a N),
    fun r => ?_⟩
  rw [coe_phiZero, ← annRes_awayToAnn h hs, ← annFrob_awayToAnn, ← map_sub, ← map_sub,
    (𝓣).annNorm_annRes, annRadOf_eq_annPowRad h hs, TeichLift.TeichFrob.annNorm_annFrob, frob_a, pow_one]
  set s : AnnRad ρ0 σ0 := ⟨(r : ℝ) ^ ((p : ℝ)⁻¹), rad_rpow_mem h hs r⟩
  have h1 := annNorm_acrisToAnn_sub_le hσ a (acrisApprox_spec a N) s
  have hs0 : (0 : ℝ) ≤ s := (rad_pos' s).le
  calc (𝓣).annNorm ρ0 σ0 s (acrisToAnn hσ a - awayToAnn ρ0 σ0 (acrisApprox a N : 𝔸)) ^ p
      ≤ ((s : ℝ) ^ N) ^ p := pow_le_pow_left₀ ((𝓣).annNorm_nonneg _ _) h1 p
    _ = (r : ℝ) ^ N := by
        rw [← pow_mul, mul_comm, pow_mul]
        congr 1
        exact Real.rpow_inv_natCast_pow (σ1.2.1.trans_le r.2.1).le hp.out.ne_zero
    _ ≤ (ρ1 : ℝ) ^ N := pow_le_pow_left₀ (rad_pos' r).le r.2.2 N
end GroundTheory.PAdicHodge.WAFrac
