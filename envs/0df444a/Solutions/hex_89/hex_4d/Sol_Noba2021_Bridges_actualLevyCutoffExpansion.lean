-- Prove2me | solution 1 for Noba2021.Bridges.actualLevyCutoffExpansion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:38:51.482183+00:00
-- url     : https://prove2.me/submissions/af7fddfd-9fb7-41a0-a515-8b3ba70939b4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_57.hex_42.Thm_Noba2021_Bridges_levyIncrementCutoffConvolution
import Theorems.hex_f9.hex_8c.Thm_Noba2021_Bridges_convolutionLipschitzFirstMoment
import Theorems.hex_db.hex_c0.Thm_Noba2021_Bridges_centeredIndependentNoiseError
import Theorems.hex_7f.hex_56.Thm_Noba2021_Bridges_smallJumpLawVarianceBound
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Theorems.hex_ce.hex_ce.Thm_Noba2021_Bridges_largeJumpCutoffFirstMoment
import Theorems.hex_bb.hex_9e.Thm_Noba2021_Bridges_finiteCutoffStepBound
import Theorems.hex_bc.hex_21.Thm_Noba2021_Bridges_finiteCutoffTimeRemainderShape
import Theorems.hex_26.hex_63.Thm_Noba2021_Bridges_cutoffGeneratorErrorForTaylorPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (C₂ C₃ E : ℝ) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (hE : 0≤E)
    (he : ∀ x, |e x|≤E)
    (hTaylor : ∀ x z, |w (x+z)-w x-d x*z|≤C₂*z^2)
    (hTaylor₃ : ∀ x z, |w (x+z)-w x-d x*z-e x/2*z^2|≤C₃*|z|^3)
    (hJump : ∀ x, Integrable (jumpIntegrand w d x) M.ν)
    (η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
    ∃ K : ℝ, 0≤K ∧ ∀ t : ℝ≥0, t≤1 → ∀ x : ℝ,
      |(∫ ω, w (x+M.X t ω) ∂P)-w x-(t:ℝ)*generator M w d e x| ≤
        (t:ℝ)*(5*C₂*(∫ z in {z : ℝ | |z|<η}, z^2 ∂M.ν)+K*Real.sqrt (t:ℝ)) := by
  let S := {z : ℝ | |z|<η}
  let A := {z : ℝ | η≤|z|}
  let μ := M.ν.restrict A
  let ζ := M.ν.restrict S
  let v := M.σ2
  let c (z : ℝ) := if |z|<1 then z else 0
  let b := M.γ-(∫ z, c z ∂μ)
  let N := gaussianReal 0 v
  let m := ∫ z, |z| ∂μ
  let r := (μ univ).toReal
  let u := ∫ z, |z| ∂N
  let u₃ := ∫ z, |z|^3 ∂N
  let en := ∫ z, z^2 ∂ζ
  let K := E/2*b^2+4*C₃*(|b|^3+u₃)+2*(L:ℝ)*r*m+2*(L:ℝ)*r*(|b|+u)
  have hn : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  letI : IsFiniteMeasure μ := ⟨by
    change (M.ν.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hn.measure_setOf_abs_ge_lt_top hη⟩
  have hm := Noba2021.Bridges.largeJumpCutoffFirstMoment M.ν hn hBig η hη
  have hζ := (Noba2021.Bridges.restrictedLevyMeasureCutoff M.ν hn η hη₁).2.2
  have hS : ∀ᵐ z ∂ζ, |z|<1 :=
    (ae_restrict_mem (show MeasurableSet S from measurableSet_lt measurable_abs measurable_const)).mono
      (fun z hz => (show |z|<η from hz).trans_le hη₁)
  have hShape (t : ℝ≥0) (ht : t≤1) :=
    Noba2021.Bridges.finiteCutoffTimeRemainderShape b C₃ E u u₃ (L:ℝ) r m (t:ℝ) h₃ hE
      (integral_nonneg (fun _ => abs_nonneg _)) (integral_nonneg (fun _ => by positivity))
      L.coe_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ => abs_nonneg _))
      ⟨t.coe_nonneg,by exact_mod_cast ht⟩
  refine ⟨K,(hShape 0 (by norm_num)).1,?_⟩
  intro t ht x
  obtain ⟨J,FN,hJ,hFN,hI,hM,hI₂,hJE,hFNE,hEq⟩ :=
    Noba2021.Bridges.levyIncrementCutoffConvolution M η hη hη₁ t
  let G := gaussianReal (b*(t:ℝ)) (t*v)
  let Q := G∗J
  let Γ (x : ℝ) := b*d x+(v:ℝ)/2*e x+(∫ z, w (x+z)-w x ∂μ)
  haveI : IsProbabilityMeasure J := hJ
  haveI : IsProbabilityMeasure FN := hFN
  haveI : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (G∗J)
    infer_instance
  have hF := Noba2021.Bridges.finiteCutoffStepBound μ J hm t v hJE b C₃ E
    h₃ hE w d e L hw he hTaylor₃
  have hv := Noba2021.Bridges.smallJumpLawVarianceBound ζ FN hζ hI₂ hS (t:ℝ)
    t.coe_nonneg hFNE
  have hNoise := Noba2021.Bridges.centeredIndependentNoiseError Q FN w d x C₂ L hw h₂
    hF.1 hI hM hI₂ hTaylor
  have hConv := (Noba2021.Bridges.convolutionLipschitzFirstMoment Q FN hF.1 hI w L hw).2.2 x
  have hLaw : (∫ ω, w (x+M.X t ω) ∂P) =
      ∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(Q.prod FN) := by
    have hMeas : AEMeasurable (M.X t) P := ((M.adapted t).mono (F.le t) le_rfl).aemeasurable
    have H := integral_map hMeas
      (show AEStronglyMeasurable (fun z : ℝ => w (x+z)) (P.map (M.X t)) from (hw.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    change (∫ z, w (x+z) ∂P.map (M.X t))=(∫ ω, w (x+M.X t ω) ∂P) at H
    have hg : (t:ℝ)*(M.γ-(∫ z, c z ∂μ))=b*(t:ℝ) := mul_comm _ _
    change P.map (M.X t)=(gaussianReal ((t:ℝ)*(M.γ-(∫ z, c z ∂μ))) (t*v)∗J)∗FN at hEq
    rw [hg] at hEq
    change P.map (M.X t)=Q∗FN at hEq
    rw [← H,hEq,hConv.2]
  have hN : |(∫ ω, w (x+M.X t ω) ∂P)-(∫ z, w (x+z) ∂Q)|≤
      4*C₂*(t:ℝ)*en := by
    rw [hLaw]
    exact hNoise.trans ((mul_le_mul_of_nonneg_left hv h₂).trans_eq (by unfold en; ring))
  have hQ : |(∫ z, w (x+z) ∂Q)-w x-(t:ℝ)*Γ x|≤K*((t:ℝ)*Real.sqrt (t:ℝ)) := by
    have H := (hF.2 x).trans (hShape t ht).2
    have heq : b*d x+e x/2*(v:ℝ)+(∫ z, w (x+z)-w x ∂μ)=Γ x := by unfold Γ; ring
    rw [← heq]
    unfold K
    exact H
  have hΓ := Noba2021.Bridges.cutoffGeneratorErrorForTaylorPayoff M w d e hw.continuous.measurable
    C₂ h₂ hTaylor η hη hη₁ x (hJump x)
  change |Γ x-generator M w d e x|≤C₂*en at hΓ
  let α := (∫ ω, w (x+M.X t ω) ∂P)-(∫ z, w (x+z) ∂Q)
  let β := (∫ z, w (x+z) ∂Q)-w x-(t:ℝ)*Γ x
  let γ := (t:ℝ)*(Γ x-generator M w d e x)
  rw [show (∫ ω, w (x+M.X t ω) ∂P)-w x-(t:ℝ)*generator M w d e x=
    α+β+γ by unfold α β γ; ring]
  have H := abs_add_le (α+β) γ
  have H' := abs_add_le α β
  have hγ : |γ|≤(t:ℝ)*C₂*en := by
    unfold γ
    rw [abs_mul,abs_of_nonneg t.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hΓ t.coe_nonneg).trans_eq (by ring)
  exact (H.trans (add_le_add_left H' _)).trans
    ((add_le_add (add_le_add hN hQ) hγ).trans_eq (by unfold en ζ S; ring))
