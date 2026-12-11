-- Prove2me | solution 1 for Mata2024.Bridges.generatorPatchAtCandidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:22.230954+00:00
-- url     : https://prove2.me/submissions/5376c4f9-cc81-453b-af4e-facca529d026

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_29.hex_57.Thm_Mata2024_Bridges_generatorExteriorContinuousFromUnitMoment
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_08.hex_bd.Thm_Noba2021_Bridges_generatorConcaveAboveBarrier
import Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_generatorPatchRightContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hMoment : Integrable (M.X 1) P) (a α r : ℝ) (ha : 0≤a) (hr : 0≤r) (haPos : ¬BV M → 0<a)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (L : ℝ≥0) (f d e w : ℝ→ℝ) (hLip : LipschitzWith L f)
    (hd : Measurable d) (h₁ : Cline1 f d) (h₂ : ¬BV M → Cline2 f d e)
    (hf : ConcaveOn ℝ univ f) (hw : ContinuousOn w (Ici 0)) (hwC : ConcaveOn ℝ (Ici 0) w)
    (hAff : ∀ x≥a,f x=f a+x-a) (hD : ∀ x≥a,d x=1 ∧ e x=0)
    (hI : ∀ x>0,Integrable (jumpIntegrand f d x) M.ν)
    (hG₀ : ∀ x∈Ioo 0 a,generator M f d e x-α*f x+r*w x=0) :
    let G (x : ℝ) := generator M f d e x-α*f x+r*w x
    let g (x : ℝ) := if a≤x then G x else 0
    Measurable g ∧ (∀ x>0,g x=G x) ∧ (∀ x≥0,ContinuousWithinAt g (Ici x) x) ∧
      (∀ B≥0,∃ C≥0,∀ x∈Icc (0:ℝ) B,|g x|≤C) ∧ ConcaveOn ℝ (Ici a) g := by
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let G (x : ℝ) := generator M f d e x-α*f x+r*w x
  let g (x : ℝ) := if a≤x then G x else 0
  obtain ⟨N₁,N₂⟩ := Mata2024.Bridges.mataClineToNoba f d e hd h₁
  have N₂' : ¬Noba2021.BV N → Noba2021.Cline2 f d e := fun h => N₂ (h₂ h)
  have hC := Mata2024.Bridges.generatorExteriorContinuousFromUnitMoment N hMoment hBig
    f d e L hLip N₁ N₂' a α haPos hD
  have hGC : ContinuousOn G (Ici a) := hC.add ((hw.mono (Ici_subset_Ici.mpr ha)).const_mul r)
  obtain ⟨hgm,hgE,hgR,hgB⟩ := Noba2021.Bridges.generatorPatchRightContinuous G a ha hGC hG₀
  have hIE (x : ℝ) (hx : a≤x) : Integrable (jumpIntegrand f d x) M.ν := by
    rcases (ha.trans hx).eq_or_lt with hz|hp
    · have hBV : Noba2021.BV N := by
        by_contra hb
        exact ((haPos hb).trans_le hx).ne' hz.symm
      have hν := (Noba2021.Bridges.bvUncompensatedMarginalChar N hBV hBig).1
      let S : Set ℝ := {z : ℝ | |z|<1}
      have hZ : Integrable (S.indicator id) M.ν :=
        (integrable_indicator_iff (measurableSet_lt measurable_abs measurable_const)).mpr
          (hν.integrableOn.mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun z => by simp [Real.norm_eq_abs]))
      have hJ : Integrable (fun z => f (x+z)-f x) M.ν :=
        (hν.const_mul (L:ℝ)).mono'
          ((hLip.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable
          (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hLip.norm_sub_le (x+z) x))
      convert hJ.sub (hZ.const_mul (d x)) using 1
      funext z
      unfold jumpIntegrand S
      by_cases hz : |z|<1 <;> simp [hz]
    · exact hI x hp
  have hConc : ConcaveOn ℝ (Ici a) G := by
    have h0 := Noba2021.Bridges.generatorConcaveAboveBarrier N f d e a α hf hAff hD hIE
    exact h0.add ((hwC.subset (Ici_subset_Ici.mpr ha) (convex_Ici a)).smul hr)
  exact ⟨hgm,hgE,hgR,hgB,hConc.congr (fun x hx => (if_pos hx).symm)⟩
