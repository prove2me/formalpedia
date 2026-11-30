-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.eq_fderiv_of_locally_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:25.276796+00:00
-- url     : https://prove2.me/submissions/9e8a4157-b601-4556-a439-0c5b52be63c5

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution {k : E → F} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ k (ball 0 r))
    (ha : ∀ z ∈ ball (0 : E) (r / 2), ∀ w ∈ ball (0 : E) (r / 2), k (z + w) = k z + k w) :
    ∀ z ∈ ball (0 : E) (r / 2), k z = fderiv ℂ k 0 z := by
  intro z hz
  have h0mem : (0 : E) ∈ ball (0 : E) (r / 2) := mem_ball_self (by linarith)
  have hk0 : k 0 = 0 := by
    have h00 := ha 0 h0mem 0 h0mem
    rw [add_zero] at h00
    have h00' : k 0 + k 0 = k 0 + 0 := by rw [add_zero]; exact h00.symm
    exact add_left_cancel h00'
  have hmul : ∀ N : ℕ, 0 < N → k z = (N : ℂ) • k ((N : ℂ)⁻¹ • z) := by
    intro N hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hnorm : ∀ n : ℕ, n ≤ N → (n : ℂ) • ((N : ℂ)⁻¹ • z) ∈ ball (0 : E) (r / 2) := by
      intro n hn
      rw [mem_ball_zero_iff] at hz ⊢
      rw [smul_smul, norm_smul]
      have hle : ‖(n : ℂ) * (N : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
          mul_inv_le_iff₀ (by exact_mod_cast hN), _root_.one_mul]
        exact_mod_cast hn
      calc ‖(n : ℂ) * (N : ℂ)⁻¹‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
        _ < r / 2 := by rwa [_root_.one_mul]
    have h1 : (N : ℂ)⁻¹ • z ∈ ball (0 : E) (r / 2) := by
      have h1' := hnorm 1 hN
      rwa [Nat.cast_one, one_smul] at h1'
    have hind : ∀ n : ℕ, n ≤ N → k ((n : ℂ) • ((N : ℂ)⁻¹ • z)) = (n : ℂ) • k ((N : ℂ)⁻¹ • z) := by
      intro n
      induction n with
      | zero => intro _; simp [hk0]
      | succ n ih =>
        intro hn
        rw [Nat.cast_succ, add_smul, one_smul, ha _ (hnorm n (Nat.le_of_succ_le hn)) _ h1,
          ih (Nat.le_of_succ_le hn), add_smul, one_smul]
    have hN' := hind N le_rfl
    rwa [smul_smul, mul_inv_cancel₀ hNc, one_smul] at hN'
  have hdiff : DifferentiableAt ℂ k 0 := hd.differentiableAt (ball_mem_nhds 0 hr)
  have hlim := hdiff.hasFDerivAt.lim z (c := fun n : ℕ => (n : ℂ)) (l := atTop) (by
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop)
  have hev : (fun n : ℕ => (n : ℂ) • (k (0 + ((n : ℂ))⁻¹ • z) - k 0)) =ᶠ[atTop] fun _ => k z := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [zero_add, hk0, sub_zero, ← hmul N hN]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
