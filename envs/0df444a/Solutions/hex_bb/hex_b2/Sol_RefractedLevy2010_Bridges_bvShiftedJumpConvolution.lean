-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvShiftedJumpConvolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:08:11.842529+00:00
-- url     : https://prove2.me/submissions/1d2fcdd6-afd3-4cda-ba61-293ff46048db

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3d.hex_c5.Thm_RefractedLevy2010_Bridges_bvJumpKernelIntegrability
import Theorems.hex_5b.hex_8d.Thm_RefractedLevy2010_Bridges_bvScaleDerivativePrimitive
import Theorems.hex_be.hex_d2.Thm_RefractedLevy2010_Bridges_classicalJumpConvolution
import Theorems.hex_cc.hex_34.Thm_RefractedLevy2010_Bridges_classicalJumpKernelTransform
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_18.hex_02.Thm_RefractedLevy2010_Bridges_positivePrimitiveLaplaceDerivative
import Theorems.hex_a7.hex_4e.Thm_RefractedLevy2010_Bridges_shiftedKernelLaplaceAssembly
import Theorems.hex_1a.hex_1d.Thm_RefractedLevy2010_Bridges_localCausalConvolutionContinuous
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

private theorem causalRestrict (K V : ℝ → ℝ) (h0 : ∀ y : ℝ, y < 0 → V y = 0) (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), K s*V (t-s)) = ∫ s in Ioc (0 : ℝ) t, K s*V (t-s) := by
  rw [← show Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t by rw [inter_comm]; rfl,
    ← Measure.restrict_restrict measurableSet_Iic,← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s _ => ?_)
  by_cases hs : s ≤ t
  · exact (indicator_of_mem (show s ∈ Iic t from hs) (fun a => K a * V (t-a))).symm
  · rw [indicator_of_notMem (show s ∉ Iic t from hs)]
    change K s*V (t-s) = 0
    rw [h0 _ (sub_neg.mpr (lt_of_not_ge hs)),mul_zero]

private theorem translatedLaplace (W : ℝ → ℝ) (θ m : ℝ) (hm : 0 ≤ m)
    (hW : IntegrableOn (fun s => Real.exp (-(θ*s))*W s) (Ioi 0)) :
    IntegrableOn (fun s => Real.exp (-(θ*s))*W (m+s)) (Ioi 0) := by
  let e (s : ℝ) := Real.exp (-(θ*s))*W s
  have hWm : IntegrableOn e (Ioi m) := hW.mono_set (Ioi_subset_Ioi hm)
  have hmp : MeasurePreserving (fun s : ℝ => m+s) volume volume :=
    measurePreserving_add_left volume m
  have hme : MeasurableEmbedding (fun s : ℝ => m+s) :=
    (Homeomorph.addLeft m).measurableEmbedding
  have he := (hmp.integrableOn_comp_preimage hme (s := Ioi m)).2 hWm
  have hS : (fun s : ℝ => m+s) ⁻¹' Ioi m = Ioi 0 := by
    ext s
    simp
  rw [hS] at he
  refine (he.const_mul (Real.exp (θ*m))).congr (Eventually.of_forall fun s => ?_)
  change Real.exp (θ*m) * (Real.exp (-(θ*(m+s)))*W (m+s)) = _
  rw [← mul_assoc,← Real.exp_add]
  ring_nf

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m z : ℝ) (hm : 0 ≤ m) (hmz : m ≤ z) :
    let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
    IntegrableOn (fun s => J s * V (z-m-s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), J s * V (z-m-s)) =
        (X.drift-δ)*W m*V (z-m) - w W V δ m z 0 := by
  let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
  let F (s : ℝ) := W (m+s)
  let D (s : ℝ) := deriv W (m+s)
  let A (θ : ℝ) := X.ψ θ-q
  have hd := hδ.1.trans (hδ.2 hBV)
  have hWm : Monotone W := by
    intro x y hxy
    by_cases hy : y < 0
    · rw [hW.1 x (hxy.trans_lt hy),hW.1 y hy]
    by_cases hx : x < 0
    · rw [hW.1 x hx]
      exact hW.2.1 y (le_of_not_gt hy)
    exact hW.2.2.2.1 (mem_Ici.mpr (le_of_not_gt hx)) (mem_Ici.mpr (le_of_not_gt hy)) hxy
  have hDm : Measurable D := (measurable_deriv (f := W)).comp (measurable_const.add measurable_id)
  have hDn (s : ℝ) : 0 ≤ D s := hWm.deriv_nonneg
  have hDL (t : ℝ) (ht : 0 ≤ t) :
      IntegrableOn D (Ioc 0 t) ∧ (∫ s in Ioc (0 : ℝ) t, D s) = F t - W m :=
    Bridges.bvScaleDerivativePrimitive X hBV hd q hq W hW m t hm ht
  have hFc : ContinuousOn F (Ici 0) :=
    hW.2.2.1.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg hm hs)
  obtain ⟨hJm,hJn,hJL,hJE⟩ := Bridges.bvJumpKernelIntegrability X hBV q W hW m hm
  have hConv (G : ℝ → ℝ) (hg : Measurable G) (hn : ∀ s, 0 ≤ G s)
      (hi : ∀ R : ℝ, 0 ≤ R → IntegrableOn G (Ioc 0 R)) :=
    Bridges.localCausalConvolutionContinuous G V hg hn hi hV.2.2.1 hV.1 hV.2.2.2.1 (fun x => by
      by_cases hx : 0 ≤ x
      · exact hV.2.1 x hx
      · rw [hV.1 x (lt_of_not_ge hx)])
  have hConvJ := hConv J hJm hJn hJL
  have hConvD := hConv D hDm hDn (fun R hR => (hDL R hR).1)
  have hCC (G : ℝ → ℝ)
      (hC : Continuous (fun x => ∫ s in Ioi (0 : ℝ), G s * V (x-s))) :
      ContinuousOn (fun x => ∫ s in Ioc (0 : ℝ) x, G s * V (x-s)) (Ici 0) := by
    simpa only [causalRestrict G V hV.1] using hC.continuousOn
  obtain ⟨β,hβ,hEx⟩ := Bridges.shiftedExponentCommonTail X δ q hδ hq
  have H := Bridges.shiftedKernelLaplaceAssembly J V F D A X.drift δ (W m) β
    (hCC J hConvJ.2) (hCC D hConvD.2) hV.2.2.1 hFc (x := z-m) (hx := sub_nonneg.mpr hmz)
      (hL := by
        intro θ hθ
        have hθ0 := zero_lt_one.trans_le (hβ.trans hθ.le)
        obtain ⟨hVθ,hWθ⟩ := hEx θ hθ.le
        obtain ⟨hWI,hWL⟩ := hW.2.2.2.2 θ hθ0.le hWθ
        obtain ⟨hVI,hVL⟩ := hV.2.2.2.2 θ hθ0.le hVθ
        have hVI' : IntegrableOn (fun s => Real.exp (-(θ*s))*V s) (Ioi 0) := by
          simpa only [neg_mul] using hVI
        have hFI := translatedLaplace W θ m hm hWI
        have hE := (positive_laplace_constant_reference θ hθ0)
        have hJTr := Bridges.classicalJumpKernelTransform J W F θ (A θ) (X.drift*W m)
          (sub_ne_zero.mpr hWθ.ne') (hJE θ hθ0) hWI hFI hWL
          (fun t ht => Bridges.classicalJumpConvolution X hBV hd q hq W hW m t hm ht)
        have hDTr := Bridges.positivePrimitiveLaplaceDerivative D (fun t => F t-W m) θ hθ0
          hDn hDL (by
            simp only [mul_sub]
            exact hFI.sub (hE.1.mul_const (W m)))
        refine ⟨?_,by dsimp [A]; linarith,?_,hJTr,?_⟩
        · intro G hG
          simp only [mem_insert_iff,mem_singleton_iff] at hG
          rcases hG with rfl|rfl|rfl|rfl
          · exact hJE θ hθ0
          · exact hVI'
          · exact hFI
          · exact hDTr.1
        · simpa only [neg_mul,A,sub_right_comm (X.ψ θ) (δ*θ) q] using hVL
        · change (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*D s) =
              θ*(∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s))*F s) - W m
          rw [hDTr.2]
          simp only [mul_sub]
          rw [integral_sub hFI (hE.1.mul_const (W m)),integral_mul_const,hE.2]
          field_simp
          <;> ring)
  change IntegrableOn (fun s => J s * V (z-m-s)) (Ioi 0) ∧ _
  refine ⟨hConvJ.1 (z-m),?_⟩
  rw [causalRestrict J V hV.1,H]
  have hInt : (∫ s in Ioc (0 : ℝ) (z-m), D s*V (z-m-s)) =
      ∫ s in m..z, V (z-s)*deriv W s := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hmz)]
    have hE : (fun s => D s*V (z-m-s)) = fun s => V (z-(m+s))*deriv W (m+s) := by
      funext s
      simp only [D,sub_add_eq_sub_sub,mul_comm]
    rw [hE]
    have EI := intervalIntegral.integral_comp_add_left
      (f := fun s => V (z-s)*deriv W s) (a := (0 : ℝ)) (b := z-m) m
    have hAdd : m+(z-m) = z := by ring
    simpa only [add_zero,hAdd] using EI
  rw [hInt]
  have hf : F (z-m) = W z := by dsimp [F]; congr 1 <;> ring
  simp only [w,sub_zero,hf]
  ring
