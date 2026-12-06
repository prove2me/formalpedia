-- Prove2me | solution 1 for GlobalTheory.ThetaDecay.norm_coef_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:19:45.981656+00:00
-- url     : https://prove2.me/submissions/843456f1-7888-44a2-9cdc-e05419296f41

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealPlaceSymplecticFormPositiveComplexStru
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Theorems.hex_44.hex_92.Thm_GlobalTheory_Size_integrableOn_mul_conj
import Theorems.hex_6a.hex_c9.Thm_GlobalTheory_ThetaDecay_dRho_heisO
import Theorems.hex_ae.hex_87.Thm_GlobalTheory_ThetaSquare_thetaFunctions_squareIntegrable_heisenbergUnitary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ThetaDecay
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ)
    {V W : HSp D} {ν : Measure (WO V W)} {𝓕 : Set (WO V W)} (hν : ν.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL W V) 𝓕 ν) (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ)
    (ξ : WO V W) {G G' : WO V W → ℂ} (hG : IsThetaFunO ψ V W G) (hG' : IsThetaFunO ψ V W G') :
    |symplAt V W τ z (compAt θ τ ξ)| * ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (G' x) ∂ν‖ ≤
      ‖∫ x in 𝓕, heisO ψ V W ξ G x * star (dRho (heisO ψ V W) θ τ z G' x) ∂ν‖ +
        ‖∫ x in 𝓕, heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G) x * star (G' x) ∂ν‖ := by
  have hA := (GlobalTheory.ThetaSquare.thetaFunctions_squareIntegrable_heisenbergUnitary D V W).2 ψ hψ
  have hU := hA.2.1
  have hDS := (hA.2.2 θ hθ).1 τ z
  have hDG := hDS.2.1 G hG
  have e := hDS.2.2 ν 𝓕 hν h𝓕 (heisO ψ V W ξ G) G' (hU.2.2.1 ξ G hG) hG'
  rw [dRho_heisO hψ hθ τ z ξ hG] at e
  set a := symplAt V W τ z (compAt θ τ ξ) with ha
  set c : ℂ := -(2 * Real.pi * Complex.I) * (a : ℂ) with hc
  have hI1 := GlobalTheory.Size.integrableOn_mul_conj hψ hν h𝓕 (hU.2.2.1 ξ _ hDG) hG'
  have hI2 := GlobalTheory.Size.integrableOn_mul_conj hψ hν h𝓕 (hU.2.2.1 ξ _ hG) hG'
  have hsplit : GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G) + c • heisO ψ V W ξ G) G' =
      GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G' + c * GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G' := by
    unfold GlobalTheory.Ker.ipO
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add hI1 (hI2.const_mul c), integral_const_mul]
  rw [hsplit] at e
  have e2 : c * GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G' =
      -GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) (dRho (heisO ψ V W) θ τ z G') -
        GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G' := by
    linear_combination e
  have hn : ‖c‖ = 2 * Real.pi * |a| := by
    rw [hc, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  have h3 : ‖c‖ * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ ≤
      ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) (dRho (heisO ψ V W) θ τ z G')‖ +
        ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ (dRho (heisO ψ V W) θ τ z G)) G'‖ := by
    rw [← norm_mul, e2, sub_eq_add_neg, ← neg_add]
    rw [norm_neg]
    exact norm_add_le _ _
  have h4 : |a| * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ ≤ ‖c‖ * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ := by
    rw [hn]
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h0 : 0 ≤ |a| * ‖GlobalTheory.Ker.ipO ν 𝓕 (heisO ψ V W ξ G) G'‖ := by positivity
    nlinarith
  exact h4.trans h3
