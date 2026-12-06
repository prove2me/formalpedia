-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceZeroMcKeanRatioV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T02:22:06.459159+00:00
-- url     : https://prove2.me/submissions/58b3a619-37cf-4356-8bad-73b6ff30c45d

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_51.hex_c0.Thm_Kyprianou_Ch09_Games_sourceModelRealLevyV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
import Theorems.hex_7e.hex_d3.Thm_Kyprianou_Ch09_positiveMeanCumulantPositiveV1
import Theorems.hex_0f.hex_78.Thm_Kyprianou_Ch09_sourceBVPositiveDriftV1
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_3f.hex_22.Thm_Kyprianou_Ch09_McKean_rawExtendedInfimum
import Theorems.hex_72.hex_64.Thm_Kyprianou_Ch09_Games_sourceBVActualFiniteMeanSlopeV1
import Theorems.hex_fa.hex_7d.Thm_Kyprianou_Ch09_Games_sourceZeroSurvivalMomentV1

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09
open scoped NNReal Topology
set_option autoImplicit false

/-- The zero-discount McKean coefficient for the same source process as
Theorem 9.14 equals its positive mean divided by its unit cumulant. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hW : B1.IsScale ψ 0 W) :
    let m := d - ∫ w, S 1 w ∂P
    AEMeasurable (B1.pathInfAt X ⊤) P ∧
      (∀ᵐ w ∂P, B1.pathInfAt X ⊤ w ≤ 0) ∧
      (∫ w, Real.exp (B1.pathInfAt X ⊤ w) ∂P) = m / ψ 1 ∧
      (∀ t : ℝ, 0 ≤ t → P.real {w | -B1.pathInfAt X ⊤ w ≤ t} = m * W t) := by
  intro m
  have hA := Games.sourceModelRealLevyV1 P F X hX
  have hE : X 1 =ᵐ[P] fun w => d - S 1 w := by
    filter_upwards [hBV.2.2.2.1] with w hw
    simpa using hw 1
  have hi : Integrable (X 1) P :=
    ((integrable_const (μ := P) d).sub hMean).congr hE.symm
  have hμ : 0 < ∫ w, X 1 w ∂P := by
    rw [integral_congr_ae hE, integral_sub (integrable_const d) hMean]
    simpa [measureReal_def, sub_pos] using hM
  have hmom (θ : ℝ) (hθ : 0 ≤ θ) :
      Integrable (fun w => Real.exp (θ * X 1 w)) P ∧
        (∫ w, Real.exp (θ * X 1 w) ∂P) = Real.exp (ψ θ) := by
    simpa using hBV.2.2.1 θ hθ 1
  obtain ⟨hψ0,hψPos⟩ := positiveMeanCumulantPositiveV1 P (X 1) ψ hi hμ hmom
  have hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t => X t w)) := by
    intro ha
    have hle : (fun w => Real.exp (1 * X 1 w)) ≤ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [ha] with w hw
      have h0 := hw (zero_le (a := (1 : ℝ≥0)))
      change X 1 w ≤ X 0 w at h0
      rw [hX.1.start_zero] at h0
      rw [one_mul,←Real.exp_zero]
      exact Real.exp_le_exp.mpr h0
    have hp := integral_mono_ae (hmom 1 zero_le_one).1 (integrable_const 1) hle
    rw [(hmom 1 zero_le_one).2] at hp
    have hp1 : Real.exp (ψ 1) ≤ 1 := by simpa [measureReal_def] using hp
    have hh := Real.exp_lt_exp.mpr hψ
    rw [Real.exp_zero] at hh
    exact (not_le_of_gt hh) hp1
  obtain ⟨D,hD,_,hExp⟩ := bvSourceModelToChapterEightV1 P F X ψ d S Jm hX hBV hNA
  obtain ⟨V,hV,_⟩ := source_result81_scale_exists_positive Ω P D ψ hExp
  have hroot := (hV 0 le_rfl).1
  have hφ : Phi ψ 0 = 0 := by
    by_contra hn
    have hp : 0 < Phi ψ 0 := lt_of_le_of_ne hroot.2.1.1 (Ne.symm hn)
    exact (hψPos _ hp).ne' hroot.2.1.2
  have hDom : IsScaleTransformDomainBridge ψ 0 := by
    refine ⟨hroot,?_⟩
    rw [hφ]
    intro θ hθ
    constructor
    · exact hψPos θ
    · intro hθψ
      by_contra! hn
      have he : θ = 0 := le_antisymm hn hθ
      simpa only [he,hψ0,lt_self_iff_false] using hθψ
  have hWv := sourceScaleEqChapterEightV1 ψ 0 W (V 0) hW (hV 0 le_rfl) hDom
  obtain ⟨hDrift,_⟩ := sourceBVPositiveDriftV1 P F X S ψ d Jm hX hBV hMean hM
  obtain ⟨_, hm⟩ := Games.sourceBVActualFiniteMeanSlopeV1 P X S ψ d Jm hBV hMean hM
  let Y := fun w t => X t w
  have h0 (w : Ω) : Y w 0 = 0 := congrFun hX.1.start_zero w
  have hR : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (Y w) (Ici t) t :=
    hX.1.cadlag_ae.mono fun _ hw t => (hw t).1
  have hB : ∀ᵐ w ∂P, BddBelow (range (Y w)) := by
    filter_upwards [hX.1.cadlag_ae,hDrift] with w hw hd
    exact (McKean.compactAndDriftPathBounds (Y w) (fun t => (hw t).1)
      (fun t => (hw t).2)).2.1 hd
  have hTop : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ⊤} = univ := by
    ext t
    simp only [mem_ofPred_eq,mem_univ,le_top]
  obtain ⟨Q,hQ,hRep⟩ := McKean.rawExtendedInfimum
  have hI : AEMeasurable (B1.pathInfAt X ⊤) P := by
    have hY : Measurable Y := measurable_pi_lambda _ (fun t => hA.1 t)
    apply (hQ.comp (hY.prodMk measurable_const)).aemeasurable.congr
    filter_upwards [hR,hB,hX.1.cadlag_ae] with w hr hb hc
    have hBc (T : ℝ≥0) : BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = Y w t} := by
      apply hb.mono
      rintro y ⟨t,_,rfl⟩
      exact ⟨t,rfl⟩
    exact hRep (Y w) (h0 w) hr hBc ⊤ (by rw [hTop,image_univ]; exact hb)
  have hNonpos : ∀ᵐ w ∂P, B1.pathInfAt X ⊤ w ≤ 0 := by
    filter_upwards [hB] with w hb
    rw [B1.pathInfAt,hTop,image_univ,←h0 w]
    exact csInf_le hb ⟨0,rfl⟩
  refine ⟨hI,hNonpos,?_⟩
  have hWD : DriftsToPositiveInfinity P D.X := by rw [hD]; exact hDrift
  simpa only [hD] using Games.sourceZeroSurvivalMomentV1 Ω P D ψ V W hExp hV hWD hW hWv hψ
      m hm (by simpa only [hD] using hI)
      (by simpa only [hD] using ae_of_all P h0) (by simpa only [hD] using hB)
