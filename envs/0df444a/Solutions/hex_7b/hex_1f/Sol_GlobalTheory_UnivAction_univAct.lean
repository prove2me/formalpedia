-- Prove2me | solution 1 for GlobalTheory.UnivAction.univAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:39.626503+00:00
-- url     : https://prove2.me/submissions/119428c1-3ba4-4c32-a8ab-13515227c3b9

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackFormStatement
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulActionStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalyticStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Theorems.hex_ad.hex_a8.Thm_GlobalTheory_UnivAction_tauU_symPart_of_isSymm
import Theorems.hex_ba.hex_be.Thm_GlobalTheory_UnivAction_riem_vecMul_sp
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_T_flat_coords_symplectic_pullback_form
import Theorems.hex_0e.hex_30.Thm_GlobalTheory_T_period_flat_map_real_analytic
import Theorems.hex_10.hex_c2.Thm_GlobalTheory_T_period_map_symplectic_transform
import Theorems.hex_96.hex_41.Thm_GlobalTheory_T_siegel_action_is_mul_action
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_T_siegel_period_map_simply_connected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UnivAction
namespace GlobalTheory.UnivAction
theorem _root_.solution : ∀ g : ℕ, ∀ γ : Sp g, Set.BijOn (actU γ) (cov (siegel g) g) (cov (siegel g) g) ∧
    DifferentiableOn ℂ (actU γ) (cov (siegel g) g) ∧
    (∀ P ∈ cov (siegel g) g, IsUnit (den γ (tauU P.1)) ∧ tauU (actU γ P).1 = moeb γ (tauU P.1) ∧
      flat tauU (actU γ P) = flat tauU P ᵥ* (γ⁻¹).mat ∧ pull (actU γ) (om0 tauU) P = om0 tauU P ∧
      (P.2 = 0 → (actU γ P).2 = 0)) := by
  intro g γ
  have hU := (GlobalTheory.T.siegel_period_map_simply_connected g).1
  have hO : IsOpen (cov (siegel g) g) := hU.1.prod isOpen_univ
  have hb := fun δ : Sp g => GlobalTheory.T.period_map_symplectic_transform hU δ
  have hgrp := GlobalTheory.T.siegel_action_is_mul_action g
  have hsym : ∀ δ : Sp g, ∀ s ∈ siegel g, tauU (symPart (moeb δ (tauU s))) = moeb δ (tauU s) :=
    fun δ s hs => tauU_symPart_of_isSymm ((hb δ).1.2.2 s hs).1
  have hmaps : ∀ δ : Sp g, Set.MapsTo (actU δ) (cov (siegel g) g) (cov (siegel g) g) := by
    intro δ P hP
    refine ⟨?_, Set.mem_univ _⟩
    show IsSiegel (tauU (symPart (moeb δ (tauU P.1))))
    rw [hsym δ P.1 hP.1]
    exact (hb δ).1.2.2 _ hP.1
  have hinv : ∀ P ∈ cov (siegel g) g, actU γ⁻¹ (actU γ P) = P := fun P hP => by
    rw [← hgrp.2 _ _ P hP, inv_mul_cancel, hgrp.1 P hP]
  have hinv' : ∀ P ∈ cov (siegel g) g, actU γ (actU γ⁻¹ P) = P := fun P hP => by
    rw [← hgrp.2 _ _ P hP, mul_inv_cancel, hgrp.1 P hP]
  have hbij : Set.BijOn (actU γ) (cov (siegel g) g) (cov (siegel g) g) := by
    refine ⟨hmaps γ, fun P hP Q hQ h => ?_, fun P hP => ⟨actU γ⁻¹ P, hmaps γ⁻¹ hP, hinv' P hP⟩⟩
    calc P = actU γ⁻¹ (actU γ P) := (hinv P hP).symm
      _ = actU γ⁻¹ (actU γ Q) := by rw [h]
      _ = Q := hinv Q hQ
  have hdiff : DifferentiableOn ℂ (actU γ) (cov (siegel g) g) := by
    have h1 : DifferentiableOn ℂ (fun P : Pt (symMat g) g => fun i j => moeb γ (tauU P.1) i j)
        (cov (siegel g) g) :=
      differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j =>
        ((hb γ).1.2.1 i j).comp differentiableOn_fst fun P hP => hP.1
    have h2 := ((symPartL g).differentiable.comp_differentiableOn h1).prodMk
      (differentiable_snd.comp_differentiableOn (hb γ).2.2)
    refine h2.congr fun P _ => ?_
    rfl
  have hflat : ∀ P ∈ cov (siegel g) g, flat tauU (actU γ P) = flat tauU P ᵥ* (γ⁻¹).mat :=
    fun P hP => by
      rw [← (GlobalTheory.T.flat_coords_symplectic_pullback_form hU γ P hP).1]
      show flatOf (tauU (symPart (moeb γ (tauU P.1)))) (P.2 ᵥ* (den γ (tauU P.1))⁻¹) =
        flatOf (moeb γ (tauU P.1)) (P.2 ᵥ* (den γ (tauU P.1))⁻¹)
      rw [hsym γ P.1 hP.1]
  have hfd : ∀ Q ∈ cov (siegel g) g, DifferentiableAt ℝ (flat tauU) Q := fun Q hQ =>
    ((GlobalTheory.T.period_flat_map_real_analytic hU).1 Q hQ).differentiableAt
  have hAd : ∀ P ∈ cov (siegel g) g, DifferentiableAt ℝ (actU γ) P := fun P hP =>
    (hdiff.differentiableAt (hO.mem_nhds hP)).restrictScalars ℝ
  let L : Fl g →L[ℝ] Fl g := LinearMap.toContinuousLinearMap (Matrix.vecMulLinear (γ⁻¹).mat)
  have hpull : ∀ P ∈ cov (siegel g) g, pull (actU γ) (om0 tauU) P = om0 tauU P := by
    intro P hP
    have hc : fderiv ℝ (flat tauU ∘ actU γ) P =
        (fderiv ℝ (flat tauU) (actU γ P)).comp (fderiv ℝ (actU γ) P) :=
      fderiv_comp P (hfd _ (hmaps γ hP)) (hAd P hP)
    have he : flat tauU ∘ actU γ =ᶠ[nhds P] ⇑L ∘ flat tauU :=
      Filter.eventually_of_mem (hO.mem_nhds hP) fun Q hQ => by
        simp only [Function.comp_apply, L, LinearMap.coe_toContinuousLinearMap',
          Matrix.vecMulLinear_apply, hflat Q hQ]
    have hL : fderiv ℝ (⇑L ∘ flat tauU) P = L.comp (fderiv ℝ (flat tauU) P) :=
      (L.hasFDerivAt.comp P (hfd P hP).hasFDerivAt).fderiv
    have key : ∀ w, fderiv ℝ (flat tauU) (actU γ P) (fderiv ℝ (actU γ) P w) =
        fderiv ℝ (flat tauU) P w ᵥ* (γ⁻¹).mat := by
      intro w
      have := congrArg (fun T : Pt (symMat g) g →L[ℝ] Fl g => T w)
        (hc.symm.trans (he.fderiv_eq.trans hL))
      simpa [L] using this
    ext v
    simp only [pull, om0, dflat, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    show riem _ _ = riem _ _
    simp only [Function.comp_apply, key]
    exact riem_vecMul_sp γ⁻¹ _ _
  refine ⟨hbij, hdiff, fun P hP => ⟨(hb γ).2.1 P.1 hP.1, hsym γ P.1 hP.1, hflat P hP, hpull P hP,
    fun h => ?_⟩⟩
  simp [actU, h]
end GlobalTheory.UnivAction
