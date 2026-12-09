-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.progressiveOccupationDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:32.054304+00:00
-- url     : https://prove2.me/submissions/2cf624af-ed22-475b-bcc2-d9865a3dd593

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Occupation through the current time is an adapted continuous process;
hence its exponential discount is measurable at stopping times. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (p q : ℝ) :
    IsStronglyProgressive 𝓕 (fun t ω => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))) := by
  let A (t : ℝ≥0) (ω : Ω) := (negativeOccupation U t ω).toReal
  have hM (t : ℝ≥0) : Measurable[𝓕 t] (A t) := by
    let V (s : ℝ≥0) (ω : Ω) := U (min s t) ω
    have hV (s : ℝ≥0) : Measurable[𝓕 t] (V s) :=
      (hA (min s t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
    have hVR (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici s) s := by
      have hh : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
        fun u hu => show min s t ≤ min u t from min_le_min (show s ≤ u from hu) le_rfl
      have hcts : Continuous (fun u : ℝ≥0 => min u t) := continuous_id.min continuous_const
      exact (hR ω (min s t)).comp (f := fun u : ℝ≥0 => min u t) hcts.continuousWithinAt hh
    have hVj := @rightContinuous_measurable_sections_joint_evaluation Ω (𝓕 t) V hV hVR
    letI : MeasurableSpace Ω := 𝓕 t
    let R : Set (Ω × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ (t:ℝ) ∧ V z.2.toNNReal z.1 < 0}
    let K (z : Ω × ℝ) := (z.2.toNNReal,z.1)
    have hK : Measurable K :=
      (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    have hVK : Measurable (fun z : Ω × ℝ => V z.2.toNNReal z.1) := hVj.comp hK
    have hRset : MeasurableSet R := (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt hVK measurable_const))
    have hO : Measurable (fun ω : Ω => volume (Prod.mk ω ⁻¹' R)) :=
      measurable_measure_prodMk_left hRset
    have he (ω : Ω) : volume (Prod.mk ω ⁻¹' R) = negativeOccupation U t ω := by
      unfold negativeOccupation
      congr 1
      ext r
      change (0 < r ∧ r ≤ (t:ℝ) ∧ U (min r.toNNReal t) ω < 0) ↔ _
      constructor <;> rintro ⟨h0,h1,h2⟩ <;> refine ⟨h0,h1,?_⟩
      · rwa [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr h1)] at h2
      · rwa [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr h1)]
    change @Measurable Ω ℝ (𝓕 t) _ (A t)
    simpa only [A,he] using hO.ennreal_toReal
  have hVol (t : ℝ≥0) (ω : Ω) : negativeOccupation U t ω ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isCompact_Icc.measure_lt_top : volume (Icc (0:ℝ) (t:ℝ)) < ⊤))
    exact fun r hr => ⟨hr.1.le,hr.2.1⟩
  have hInc (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) :
      0 ≤ A t ω - A s ω ∧ A t ω - A s ω ≤ (t:ℝ)-(s:ℝ) := by
    let N (u : ℝ≥0) : Set ℝ := {r | 0 < r ∧ r ≤ (u:ℝ) ∧ U r.toNNReal ω < 0}
    have hSec : Measurable (fun s => U s ω) := by
      exact (rightContinuous_measurable_sections_joint_evaluation U
        (fun s => (hA s).mono (𝓕.le _) le_rfl) hR).comp (measurable_id.prodMk measurable_const)
    have hn (u : ℝ≥0) : MeasurableSet (N u) :=
      (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_lt (hSec.comp measurable_real_toNNReal) measurable_const))
    have hSub : N s ⊆ N t := fun v hv => ⟨hv.1,hv.2.1.trans (by exact_mod_cast hst),hv.2.2⟩
    have hd : N t \ N s ⊆ Ioc (s:ℝ) (t:ℝ) := by
      intro v hv
      refine ⟨lt_of_not_ge (fun h => hv.2 ⟨hv.1.1,h,hv.1.2.2⟩),hv.1.2.1⟩
    have he : volume (N t \ N s) = volume (N t) - volume (N s) :=
      measure_sdiff hSub (hn s).nullMeasurableSet (hVol s ω)
    have hk : volume (N s) ≤ volume (N t) := measure_mono hSub
    have hD (u : ℝ≥0) : A u ω = (volume (N u)).toReal := rfl
    rw [hD s,hD t,←ENNReal.toReal_sub_of_le hk (hVol t ω),←he]
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have hF : volume (Ioc (s:ℝ) (t:ℝ)) ≠ ⊤ := ne_of_lt
      ((measure_mono (μ := volume) Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top)
    have H := ENNReal.toReal_mono hF (measure_mono hd)
    rwa [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hst))] at H
  have hC (ω : Ω) : Continuous (fun t => A t ω) := by
    apply LipschitzWith.continuous (K := 1)
    intro s t
    rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist,
      ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist s t),Real.dist_eq,NNReal.dist_eq]
    rcases le_total s t with h | h
    · have H := hInc ω h
      rw [abs_of_nonpos (by linarith [H.1]), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      linarith [H.2]
    · have H := hInc ω h
      rw [abs_of_nonneg H.1,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      exact H.2
  apply StronglyAdapted.isStronglyProgressive_of_continuous
  · intro t
    exact (((measurable_const.sub (measurable_const.mul (hM t))).exp).ennreal_ofReal).stronglyMeasurable
  · intro ω
    exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).sub (continuous_const.mul (hC ω))))
