-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:46.877153+00:00
-- url     : https://prove2.me/submissions/38e36c43-768a-412e-9888-6629acd0dc23

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_a6.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_le_max_of_mem_Icc
import Theorems.hex_e6.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx_convAll
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_53.hex_db.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_approx_sol
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_56.hex_fe.Thm_GroundTheory_PAdicHodge_tendsto_fwdConst_terms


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) {σ : Set.Ioo (0 : ℝ) 1}
    (z : T.RobbaExt σ) (r : Set.Ioc (0 : ℝ) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t d R : T.B, T.ConvAll t ∧ T.ConvAll R ∧ ∃ hd : T.ConvAll d,
      F.toB t - algebraMap Γ T.B T.π ^ c * t = d - R ∧
      (∀ ρ : Set.Ioc (0 : ℝ) σ, (r : ℝ) ≤ ρ →
        T.extNorm σ ρ (z - T.ofAll d hd σ) ≤ ε ∧ gaussNorm (T.coeffB R) ρ ≤ ε) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 → gaussNorm (T.coeffB t) ρ ≤
        max 2 (fwdConst (p ^ F.a) c ρ * ρ ^ (-(c : ℤ))) * gaussNorm (T.coeffB d) ρ) := by
  have hq := F.two_le_q ha
  obtain ⟨d, hd, hzd⟩ := exists_approx_convAll z r hε
  have hr0 : (0 : ℝ) < r := r.2.1
  have hr1 : (r : ℝ) < 1 := rad_lt_one σ r
  set D := max (gaussNorm (T.coeffB d) r) (gaussNorm (T.coeffB d) σ)
  have hD : 0 ≤ D := le_max_of_le_left (gaussNorm_nonneg hr0)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (r : ℝ) ^ (-((c * K : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ ((p ^ F.a) ^ K - 1) * D
      ≤ ε := by
    have := (tendsto_fwdConst_terms hq c hr0).mul_const D
    rw [zero_mul] at this
    exact (this.eventually (ge_mem_nhds hε)).exists
  obtain ⟨t, R, heq, ht, hR⟩ := F.exists_approx_sol ha c hd K
  refine ⟨t, d, R, fun ρ h0 h1 => (ht ρ h0 h1).1, fun ρ h0 h1 => (hR ρ h0 h1).1, hd, heq,
    fun ρ hρ => ⟨hzd ρ hρ, ?_⟩, fun ρ h0 h1 => (ht ρ h0 h1).2⟩
  have hρ0 : (0 : ℝ) < ρ := ρ.2.1
  have hρ1 : (ρ : ℝ) < 1 := rad_lt_one σ ρ
  refine (hR ρ hρ0 hρ1).2.trans (le_trans ?_ hK)
  have hdρ : gaussNorm (T.coeffB d) ρ ≤ D :=
    gaussNorm_le_max_of_mem_Icc hr0 ⟨hρ, ρ.2.2⟩ (hd r hr0 hr1) (hd σ σ.2.1 σ.2.2)
  have hz : (ρ : ℝ) ^ (-((c * K : ℕ) : ℤ)) ≤ (r : ℝ) ^ (-((c * K : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hρ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hz (by positivity)) hdρ (gaussNorm_nonneg hρ0)
    (by positivity)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
