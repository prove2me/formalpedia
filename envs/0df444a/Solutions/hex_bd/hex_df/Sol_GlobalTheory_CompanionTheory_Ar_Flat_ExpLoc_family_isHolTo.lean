-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.family_isHolTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:32.102626+00:00
-- url     : https://prove2.me/submissions/fa3440cb-4dd7-4910-846d-8436c1f17bac

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_precomp
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_congr
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_pow
import Theorems.hex_33.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_pow_of_add
import Theorems.hex_a0.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_localHom_exists_nat
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_2d.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {g n : ℕ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)} {b₀ : Fin n → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) (ex : ∀ b : Fin n → ℂ, (Fin g → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G))
    (hadd : ∀ b ∈ ball b₀ ρ, ∀ z w, ex b (z + w) = ex b z * ex b w)
    (hbase : IsHolTo (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) ρ)
      (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (ex bz.1 bz.2).left)) :
    IsHolTo (ball b₀ ρ ×ˢ Set.univ) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (ex bz.1 bz.2).left) := by
  have hM : ∀ M : ℕ, 0 < M → IsHolTo (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) (M * ρ))
      (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (ex bz.1 bz.2).left) := by
    intro M hM
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hWo : IsOpen (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) (M * ρ)) := isOpen_ball.prod isOpen_ball
    have h1 : IsHolTo (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) (M * ρ))
        (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (ex p.1 ((M : ℂ)⁻¹ • p.2)).left) := by
      refine isHolTo_precomp hbase hWo (φ := fun p => (p.1, (M : ℂ)⁻¹ • p.2)) (by fun_prop) fun p hp => ⟨hp.1, ?_⟩
      have h2 : ‖p.2‖ < M * ρ := mem_ball_zero_iff.1 hp.2
      refine mem_ball_zero_iff.2 ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hMr]
      exact h2
    have h2 := isHolTo_pow hWo (fun p => ψ p.1) (fun p => ex p.1 ((M : ℂ)⁻¹ • p.2)) h1 M hM
    refine isHolTo_congr h2 fun p hp => ?_
    rw [← pow_of_add (ex p.1) (hadd p.1 hp.1), smul_inv_smul₀ hMc]
  refine ReciprocityTheory.ChartRestriction.G.PullbackSections.isHolTo_of_local fun U f p hp hU => ?_
  obtain ⟨M, hM0, hMz⟩ := localHom_exists_nat hρ ‖p.2‖
  have hh := hM M hM0 U f
  exact ⟨_, hh.1.mem_nhds ⟨⟨hp.1, mem_ball_zero_iff.2 hMz⟩, hU⟩, fun q hq => ⟨⟨hq.1.1, trivial⟩, hq.2⟩, hh.2⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
