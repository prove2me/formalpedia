-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.hessC_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:01:26.080608+00:00
-- url     : https://prove2.me/submissions/2091d22c-1a1d-4469-831f-fbd51a8c73d3

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
private theorem hessC_eq_lemma_3 {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    hessC φ z = hessL (fderiv ℝ (fderiv ℝ φ) z) := rfl
private theorem hessL_add_lemma_2 {D : ℕ} (H1 H2 : (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ) :
    hessL (H1 + H2) = hessL H1 + hessL H2 := by
  funext i k
  simp only [hessL, ContinuousLinearMap.add_apply, Pi.add_apply]
  push_cast
  ring
private theorem hessL_re_lemma {D : ℕ} (h : (Fin D → ℂ) → ℂ) (y : Fin D → ℂ)
    (hh : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ h z) :
    hessL (fderiv ℝ (fderiv ℝ fun z => (h z).re) y) = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : ((Fin D → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin D → ℂ) →L[ℝ] ℝ),
      ∀ T, L T = Complex.reCLM.comp (T.restrictScalars ℝ) :=
    ⟨(ContinuousLinearMap.compL ℝ (Fin D → ℂ) ℂ ℝ Complex.reCLM).comp
      (ContinuousLinearMap.restrictScalarsL ℂ (Fin D → ℂ) ℂ ℝ ℝ), fun T => rfl⟩
  have h1 : fderiv ℝ (fun z => (h z).re) =ᶠ[𝓝 y] fun z => L (fderiv ℂ h z) := by
    filter_upwards [hh] with z hz
    rw [hL]
    have h3 := (Complex.reCLM.hasFDerivAt.comp z
      (hz.differentiableAt.hasFDerivAt.restrictScalars ℝ)).fderiv
    simpa [Function.comp_def] using h3
  have h2 : HasFDerivAt (fun z => L (fderiv ℂ h z))
      (L.comp ((fderiv ℂ (fderiv ℂ h) y).restrictScalars ℝ)) y :=
    L.hasFDerivAt.comp y (hh.self_of_nhds.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  rw [h1.fderiv_eq, h2.fderiv]
  funext i k
  simp [hessL, hL, Complex.mul_re]
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (P : LocPot X)
    (hP : IsPotential A P) (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (x : X)
    (hx : (A.chart j).symm y ∈ P.U x) :
    hessC (fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) y =
      hessC (P.φ x ∘ (A.chart j).symm) y := by
  obtain ⟨W, hWo, hxW, G, hG, hdiff⟩ :=
    hP.2 ((A.chart j).symm y) x ((A.chart j).symm y) ⟨P.mem_U _, hx⟩
  have hN : (A.chart j).target ∩ (A.chart j).symm ⁻¹' (W ∩ P.U ((A.chart j).symm y) ∩ P.U x)
      ∈ 𝓝 y :=
    ((A.chart j).isOpen_inter_preimage_symm ((hWo.inter (P.isOpen_U _)).inter (P.isOpen_U _))).mem_nhds
      ⟨hy, ⟨hxW, P.mem_U _⟩, hx⟩
  have hS1o : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' P.U x) :=
    (A.chart j).isOpen_inter_preimage_symm (P.isOpen_U x)
  have hS2 : (A.chart j).target ∩ (A.chart j).symm ⁻¹' W ∈ 𝓝 y :=
    ((A.chart j).isOpen_inter_preimage_symm hWo).mem_nhds ⟨hy, hxW⟩
  have hcd : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (P.φ x ∘ (A.chart j).symm) z := by
    filter_upwards [hS1o.mem_nhds ⟨hy, hx⟩] with z hz
    exact (hP.1 x j).contDiffAt (hS1o.mem_nhds hz)
  have han : ∀ᶠ z in 𝓝 y, AnalyticAt ℂ (fun z => G ((A.chart j).symm z)) z := by
    filter_upwards [hS2] with z hz
    exact hG j z hz
  have hd1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (P.φ x ∘ (A.chart j).symm) z :=
    hcd.mono fun z hz => hz.differentiableAt (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))
  have hd2 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fun z => (G ((A.chart j).symm z)).re) z :=
    han.mono fun z hz => by
      have h0 : ContDiffAt ℝ 1 (fun z => G ((A.chart j).symm z)) z :=
        (hz.contDiffAt).restrict_scalars ℝ
      exact (Complex.reCLM.contDiff.contDiffAt.comp z h0).differentiableAt (by simp)
  have hcd2 : ContDiffAt ℝ 2 (fun z => (G ((A.chart j).symm z)).re) y := by
    have h0 : ContDiffAt ℝ 2 (fun z => G ((A.chart j).symm z)) y :=
      (han.self_of_nhds.contDiffAt).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.comp y h0
  have heq : (fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) =ᶠ[𝓝 y]
      fun z => (P.φ x ∘ (A.chart j).symm) z + (G ((A.chart j).symm z)).re := by
    filter_upwards [hN] with z hz
    have h4 := hdiff ((A.chart j).symm z) hz.2
    simp only [Function.comp_apply]
    linarith
  have h1 : fderiv ℝ (fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (P.φ x ∘ (A.chart j).symm) z +
        fderiv ℝ (fun z => (G ((A.chart j).symm z)).re) z := by
    filter_upwards [heq.eventuallyEq_nhds, hd1, hd2] with z hz hz1 hz2
    rw [hz.fderiv_eq]
    exact fderiv_add hz1 hz2
  have hF : fderiv ℝ (fderiv ℝ fun y' => P.φ ((A.chart j).symm y) ((A.chart j).symm y')) y =
      fderiv ℝ (fderiv ℝ (P.φ x ∘ (A.chart j).symm)) y +
        fderiv ℝ (fderiv ℝ fun z => (G ((A.chart j).symm z)).re) y := by
    rw [h1.fderiv_eq]
    exact fderiv_add
      (((contDiffAt_infty.1 hcd.self_of_nhds 2).fderiv_right (m := 1) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).differentiableAt (by simp))
      ((hcd2.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt (by simp))
  rw [hessC_eq_lemma_3, hessC_eq_lemma_3, hF, hessL_add_lemma_2, hessL_re_lemma _ y han, add_zero]
end ReciprocityTheory.AnForm.P
