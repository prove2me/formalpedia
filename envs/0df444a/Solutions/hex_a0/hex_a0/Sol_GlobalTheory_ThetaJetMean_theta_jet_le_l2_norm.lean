-- Prove2me | solution 1 for GlobalTheory.ThetaJetMean.theta_jet_le_l2_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:37:00.960738+00:00
-- url     : https://prove2.me/submissions/1197c0c5-b319-4b8c-9a76-dd1a86435647

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_ThetaJetMean_L_cauchy
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_ThetaJetMean_re_herm_pos
import Theorems.hex_39.hex_50.Thm_GlobalTheory_ThetaJetMean_re_herm_smul
import Theorems.hex_50.hex_a9.Thm_GlobalTheory_ThetaJetMean_ptwise
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaJetMean
namespace GlobalTheory.ThetaJetMean
theorem _root_.solution : ∀ (g n i : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (Hm : Matrix (Fin g) (Fin g) ℂ) (Ef : LinearMap.BilinForm ℤ Λ) (ρ : ℝ) (θ : (Fin g → ℂ) → ℂ) (Fd : Set (Fin g → ℂ)) (y : Fin g → ℂ), 1 ≤ n → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Hm.PosDef → (∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) → Function.Bijective Ef → IsLeast {t | ∃ z ∈ Λ, z ≠ 0 ∧ t = √(hermForm Hm z z).re} ρ → Differentiable ℂ θ → (∀ (l : Λ) z, ‖θ (z + l)‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm (z + l) (z + l)).re)) = ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) → IsAddFundamentalDomain Λ Fd volume → ‖iteratedDeriv i (fun t : ℂ => θ (t • y)) 0‖ ^ 2 ≤ (jetBd g n i ρ * √(Real.pi * (hermForm Hm y y).re) ^ i) ^ 2 * ((∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) / (volume Fd).toReal) := by
  intro g n i Λ _ Hm Ef ρ θ Fd y hn hs hH hE hEb hρ hθ hper hFd
  have hpt := ptwise g n Λ Hm Ef ρ θ Fd hn hs hH hE hEb hρ hθ hper hFd
  set A := (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-(Real.pi * n * (hermForm Hm z z).re))) / (volume Fd).toReal with hA
  set C0 := (√(Real.exp 1 * g.factorial) * max ((√Real.pi / 2 * ρ)⁻¹ ^ g) (√n ^ g)) ^ 2 with hC0
  have hA0 : 0 ≤ A := div_nonneg (integral_nonneg fun z => by positivity) ENNReal.toReal_nonneg
  have hCA : 0 ≤ C0 * A := mul_nonneg (sq_nonneg _) hA0
  have hy0 : 0 ≤ (hermForm Hm y y).re := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hermForm]
    · exact (re_herm_pos hH hy).le
  have hc := L_cauchy (fun t : ℂ => θ (t • y)) (Real.pi * (hermForm Hm y y).re) (√(C0 * A)) n i
    (hθ.comp (differentiable_id.smul_const y)) (by positivity) hn (by
      intro t
      have h := hpt (t • y)
      rw [re_herm_smul] at h
      rw [Real.sq_sqrt hCA]
      have hX : ‖θ (t • y)‖ ^ 2 = (‖θ (t • y)‖ ^ 2 *
          Real.exp (-(Real.pi * n * (‖t‖ ^ 2 * (hermForm Hm y y).re)))) *
          Real.exp (Real.pi * n * (‖t‖ ^ 2 * (hermForm Hm y y).re)) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hX, show (n : ℝ) * (Real.pi * (hermForm Hm y y).re) * ‖t‖ ^ 2 =
        Real.pi * n * (‖t‖ ^ 2 * (hermForm Hm y y).re) by ring]
      exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Real.sq_sqrt hCA] at hc
  refine hc.trans (le_of_eq ?_)
  rw [hC0, jetBd]
  ring
end GlobalTheory.ThetaJetMean
