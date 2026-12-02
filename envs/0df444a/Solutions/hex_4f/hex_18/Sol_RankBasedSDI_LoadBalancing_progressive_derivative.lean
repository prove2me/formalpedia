-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.progressive_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:58:22.460991+00:00
-- url     : https://prove2.me/submissions/2f446be4-5d00-4fef-97f3-227d37c1b1e2

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_pd

theorem hasDerivAt_left_quot {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t) (hf : HasDerivAt f d t) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (f t - f (max (t - 1 / ((k : ℝ) + 1)) 0))) atTop
      (𝓝 d) := by
  have hh : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (fun k : ℕ => t - 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).sub hh
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_self]
      positivity
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).comp hy
  refine hs.congr' ?_
  have hev : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ t :=
    (tendsto_order.1 hh).2 t ht |>.mono fun k hk => hk.le
  filter_upwards [hev] with k hk
  have hmax : max (t - 1 / ((k : ℝ) + 1)) 0 = t - 1 / ((k : ℝ) + 1) := max_eq_left (by linarith)
  simp only [Function.comp_apply, slope_def_field, hmax]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end Aux_RankBasedSDI_pd

open Aux_RankBasedSDI_pd in
theorem solution {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (F : Filtration ℝ≥0 mΩ) (P : Ω → ℝ → Fin N → ℝ)
    (hcont : ∀ ω (i : Fin N), ContinuousOn (fun t => P ω t i) (Set.Ici 0))
    (hadapt : ∀ t : ℝ≥0, Measurable[F t] (fun ω => P ω t)) :
    ∃ β : Ω → ℝ → Fin N → ℝ, IsProgressive F (fun (t : ℝ≥0) ω => β ω t) ∧
      ∀ ω, (∀ i : Fin N, ∃ K : ℝ≥0, LipschitzOnWith K (fun t => P ω t i) (Set.Ici 0)) →
        ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ i : Fin N,
          HasDerivAt (fun s => P ω s i) (β ω t i) t := by
  set β : Ω → ℝ → Fin N → ℝ := fun ω t i =>
    limsup (fun k : ℕ => ((k : ℝ) + 1) * (P ω t i - P ω (max (t - 1 / ((k : ℝ) + 1)) 0) i))
      atTop with hβ
  -- the process `u t ω = P ω t` is progressive
  have hu : IsProgressive F (fun (t : ℝ≥0) ω => P ω t) := by
    refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) (fun ω => ?_)
      |>.isProgressive
    · exact (hadapt t).stronglyMeasurable
    · exact continuous_pi fun i => (hcont ω i).comp_continuous NNReal.continuous_coe
        fun t => t.2
  have hshift : ∀ h : ℝ≥0, IsProgressive F (fun (t : ℝ≥0) ω => P ω (t - h : ℝ≥0)) := by
    intro h
    refine hu.comp (t := fun (t : ℝ≥0) (_ : Ω) => t - h) (fun T => ?_) (fun t ω => tsub_le_self)
    exact ((continuous_subtype_val.sub continuous_const).measurable).comp measurable_fst
  refine ⟨β, fun T => ?_, fun ω hL => ?_⟩
  · let _ : MeasurableSpace (Set.Iic T × Ω) := Subtype.instMeasurableSpace.prod (F T)
    refine measurable_pi_lambda _ fun i => ?_
    refine Measurable.limsup fun k => ?_
    have h1 : Measurable
        fun p : Set.Iic T × Ω => P p.2 p.1 i := (measurable_pi_apply i).comp (hu T)
    have h2 : Measurable
        fun p : Set.Iic T × Ω => P p.2 ((p.1 : ℝ≥0) - ⟨1 / ((k : ℝ) + 1), by positivity⟩ : ℝ≥0) i :=
      (measurable_pi_apply i).comp (hshift _ T)
    have h3 := (h1.sub h2).const_mul ((k : ℝ) + 1)
    convert h3 using 1
    funext p
    simp only [Pi.sub_apply]
    have key : (((p.1 : ℝ≥0) - ⟨1 / ((k : ℝ) + 1), by positivity⟩ : ℝ≥0) : ℝ) =
        max (((p.1 : ℝ≥0) : ℝ) - 1 / ((k : ℝ) + 1)) 0 := NNReal.coe_sub_def
    rw [key]
  · have hall : ∀ i : Fin N, ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))),
        HasDerivAt (fun s => P ω s i) (β ω t i) t := by
      intro i
      obtain ⟨K, hK⟩ := hL i
      have hd := hK.ae_differentiableWithinAt_real measurableSet_Ici
      have hne : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), t ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_Ici]
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht _ using ht
      have hmem : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), t ∈ Set.Ici (0 : ℝ) :=
        ae_restrict_mem measurableSet_Ici
      filter_upwards [hd, hne, hmem] with t hdt ht0 htm
      have htpos : 0 < t := lt_of_le_of_ne htm (Ne.symm ht0)
      have hD := (hdt.differentiableAt (Ici_mem_nhds htpos)).hasDerivAt
      have hT := hasDerivAt_left_quot htpos hD
      have : β ω t i = deriv (fun s => P ω s i) t := hT.limsup_eq
      rw [this]
      exact hD
    exact ae_all_iff.2 hall
