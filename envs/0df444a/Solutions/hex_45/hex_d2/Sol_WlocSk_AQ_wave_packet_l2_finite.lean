-- Prove2me | solution 1 for WlocSk.AQ.wave_packet_l2_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:08:02.786114+00:00
-- url     : https://prove2.me/submissions/20d233bf-cd85-418c-9fc8-b73e65e15eb4

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_aa.hex_ae.Thm_WlocSk_AQ_ae_fst
import Theorems.hex_b8.hex_ef.Thm_WlocSk_AQ_ae_snd
import Theorems.hex_eb.hex_8c.Thm_WlocSk_AQ_facts
import Theorems.hex_24.hex_33.Thm_WlocSk_AQ_wcoef_meas
import Theorems.hex_6b.hex_81.Thm_WlocSk_AQ_G_int
import Theorems.hex_3e.hex_a2.Thm_WlocSk_AQ_A_bound
import Theorems.hex_1c.hex_73.Thm_WlocSk_AQ_aF_inv
import Theorems.hex_8b.hex_a4.Thm_WlocSk_AQ_aF_meas
import Theorems.hex_dc.hex_18.Thm_WlocSk_AQ_aF_eq
import Theorems.hex_7a.hex_6b.Thm_Formalism_FourierDecayAlt_P_B2x2_ae_fst
import Theorems.hex_c1.hex_22.Thm_Formalism_FourierDecayAlt_P_B2x2_ae_snd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d6.hex_2d.Thm_Formalism_MainNotions_BridgeCSB_continuous_mulP
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_24.hex_71.Thm_WlocSk_AE_ae_fst
import Theorems.hex_b6.hex_d6.Thm_WlocSk_AE_ae_snd
import Theorems.hex_cc.hex_ef.Thm_WlocSk_continuous_mulP
import Theorems.hex_15.hex_86.Thm_WlocSk_nu_conc_of
import Theorems.hex_2c.hex_dc.Thm_WlocSk_unfold_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hSP : SProd) (hDec : Decay) (hWR : WRightInv)
    (hNU : NUnimod) (hAB : ABound) (hR : Formalism.L2.SG.HCReprodM.HCReprodDSm) (hCW : CoefWeightedLoc)
    (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN) {x₀ : Mat k r} (hx₀ : x₀ ∈ Gr k r) (ξ : Vp) :
    l2SG ν (Af z c σ π μW μN w x₀ ξ) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := hAB k r z c u v b H σ Vp π w μG μS ν μW μN hyp hR hCW x₀ hx₀ ξ
  obtain ⟨cS, -, hcS, hU⟩ := unfold_of hSP hyp
  have hnu := nu_conc_of hSG hyp
  have hσ := (facts hSG hPU hSig hyp).1
  have hGfin := G_int hDec hCW hσ hyp hx₀
  have hG := hyp.2.2.2.2.1
  have hW := hyp.2.2.2.2.2.2.2.1
  have hN := hyp.2.2.2.2.2.2.2.2.1
  have := hW.1
  have := hN.1
  have hWc := ae_fst (μN := μN) hW.2.2.1
  have hNc := ae_snd (μW := μW) hN.2.2.1
  have hf₀m : Measurable (wcoef σ (σ x₀ w) w 0) := wcoef_meas hσ _ _ le_rfl
  have hFm : Measurable (Fq σ (σ x₀ w) w μW μN ξ) :=
    hf₀m.mul ((aF_meas hσ _ _ μW μN).const_mul _)
  have hae : ∀ᵐ x ∂ν, Matrix.of x ∈ Gr k r := ae_iff.mpr hnu
  have hpt : ∀ x : Formalism.QuantumDeterminants.Mt k r, Matrix.of x ∈ Gr k r →
      (‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ≤
        ‖ξ‖ₑ * ∫⁻ p, Fq σ (σ x₀ w) w μW μN ξ (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
          ∂(μW.prod μN) := by
    intro x hx
    have h1 := A_bound hSG hPU hSig hyp x₀ ξ x hx 0 1 (fun s _ => by rw [Real.rpow_zero])
    rw [ENNReal.ofReal_one, mul_one] at h1
    have h1' : ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ ≤ ‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of x) := h1
    have hmeasp : Measurable (fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r =>
        wcoef σ (σ x₀ w) w 0 (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)) := by
      have : Continuous (fun p : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r =>
          (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j : Formalism.QuantumDeterminants.Mt k r)) :=
        continuous_mulP.matrix_mul continuous_const
      exact hf₀m.comp this.measurable
    calc (‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2
        = ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ * ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ := by
          rw [sq, enorm_eq_nnnorm]
      _ ≤ (‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of x)) * (‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of x)) :=
          mul_le_mul' h1' h1'
      _ = ‖ξ‖ₑ * ∫⁻ p, wcoef σ (σ x₀ w) w 0 (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) *
            (‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of x)) ∂(μW.prod μN) := by
          rw [lintegral_mul_const _ hmeasp, mul_assoc]
          rfl
      _ = ‖ξ‖ₑ * ∫⁻ p, Fq σ (σ x₀ w) w μW μN ξ (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
            ∂(μW.prod μN) := by
          refine congrArg (HMul.hMul ‖ξ‖ₑ) ?_
          apply lintegral_congr_ae
          filter_upwards [hWc, hNc] with p hp1 hp2
          show _ = wcoef σ (σ x₀ w) w 0 (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) *
            (‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of p.1 * Matrix.of p.2 * Matrix.of x))
          rw [aF_inv hSG hWR hNU hyp _ hp1 hp2]
  have hFb : ∀ᵐ y ∂μG, Fq σ (σ x₀ w) w μW μN ξ y ≤
      ENNReal.ofReal C * wcoef σ (σ x₀ w) w (N1H k r) y := by
    filter_upwards [ae_iff.mpr hG.2.2.1] with y hy
    have hb := hC (Matrix.of y) hy
    rw [aF_eq hSG hPU hSig hyp x₀ ξ hy] at hb
    have hy' : y ∈ {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r} := hy
    unfold Fq
    calc wcoef σ (σ x₀ w) w 0 y * (‖ξ‖ₑ * aF σ (σ x₀ w) w μW μN (Matrix.of y))
        ≤ wcoef σ (σ x₀ w) w 0 y * ENNReal.ofReal (C * opn (Matrix.of y) ^ N1H k r) := by gcongr
      _ = ENNReal.ofReal C * wcoef σ (σ x₀ w) w (N1H k r) y := by
        unfold wcoef
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy', Real.rpow_zero, mul_one,
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hC0]
        congr 1
        ring
  calc l2SG ν (Af z c σ π μW μN w x₀ ξ)
      = ∫⁻ x, (‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂ν := rfl
    _ ≤ ∫⁻ x, ‖ξ‖ₑ * ∫⁻ p, Fq σ (σ x₀ w) w μW μN ξ (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
          ∂(μW.prod μN) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hae] with x hx
        exact hpt x hx
    _ = ‖ξ‖ₑ * (cS * ∫⁻ y, Fq σ (σ x₀ w) w μW μN ξ y ∂μG) := by
        rw [lintegral_const_mul' _ _ enorm_ne_top, hU _ hFm]
    _ ≤ ‖ξ‖ₑ * (cS * ∫⁻ y, ENNReal.ofReal C * wcoef σ (σ x₀ w) w (N1H k r) y ∂μG) := by
        gcongr ‖ξ‖ₑ * (cS * ?_)
        exact lintegral_mono_ae hFb
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hcS)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGfin))
end WlocSk.AQ
