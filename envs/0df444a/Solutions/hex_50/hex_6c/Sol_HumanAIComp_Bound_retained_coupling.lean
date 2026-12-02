-- Prove2me | solution 1 for HumanAIComp.Bound.retained_coupling
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:46:32.800294+00:00
-- url     : https://prove2.me/submissions/34edc24a-e278-4267-81d0-fa8ca858e52b

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace Percentile
noncomputable section
private def q (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

/-- Right continuity includes the bottom point, even at jumps of the CDF. -/
private theorem q_le (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    q μ u ≤ t ↔ u ≤ cdf μ t := by
  let S := {x : ℝ | u ≤ cdf μ x}
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hu.2)).exists
  have ne : S.Nonempty := ⟨x,hx.le⟩
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hu.1)).exists
  have lb : BddBelow S := ⟨a,fun x hx => by
    by_contra! h; exact (ha.not_ge ((show u ≤ cdf μ x from hx).trans ((cdf μ).mono h.le)))⟩
  have att : u ≤ cdf μ (sInf S) := by
    apply ge_of_tendsto (((cdf μ).right_continuous _).mono Ioi_subset_Ici_self :
      Tendsto (cdf μ) (nhdsWithin (sInf S) (Ioi (sInf S))) (𝓝 _))
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨v,hv,hvz⟩ := exists_lt_of_csInf_lt ne (show sInf S < z from hz)
    exact (show u ≤ cdf μ v from hv).trans ((cdf μ).mono hvz.le)
  rw [q,if_pos hu]; exact ⟨fun h => att.trans ((cdf μ).mono h),fun h => csInf_le lb h⟩

private theorem meas (μ : Measure ℝ) : Measurable (q μ) := by
  apply measurable_of_Iic; intro t
  let D := Ioo (0:ℝ) 1
  have h : q μ ⁻¹' Iic t = (D ∩ Iic (cdf μ t)) ∪ (if 0 ≤ t then Dᶜ else ∅) := by
    ext u; by_cases hu : u ∈ D
    · by_cases ht : 0 ≤ t <;> simp [hu, ht, mem_preimage, q_le μ hu, D] at *
    · by_cases ht : 0 ≤ t <;> simp [q,show u ∉ Ioo 0 1 from hu, D,ht] at *
  rw [h]; apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic); split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

private def U : Measure ℝ := volume.restrict (Ioo 0 1)
private theorem law (μ : Measure ℝ) [IsProbabilityMeasure μ] : U.map (q μ) = μ := by
  symm; apply Measure.ext_of_Iic; intro t
  rw [Measure.map_apply (meas μ) measurableSet_Iic, U, Measure.restrict_apply ((meas μ) measurableSet_Iic)]
  have setEq : (q μ ⁻¹' Iic t) ∩ Ioo 0 1 = Iic (cdf μ t) ∩ Ioo 0 1 := by
    ext u; change (_ ∧ _) ↔ (_ ∧ _); by_cases h : u ∈ Ioo (0:ℝ) 1
    · simp only [h,and_true,mem_preimage,mem_Iic,q_le μ h]
    · simp [h]
  rw [setEq,← ofReal_cdf]
  by_cases h : cdf μ t = 1
  · rw [h,show Iic (1:ℝ) ∩ Ioo 0 1 = Ioo 0 1 from inter_eq_right.mpr (fun x hx => hx.2.le),Real.volume_Ioo]; simp
  · have hh := lt_of_le_of_ne (cdf_le_one μ t) h
    have eq : Iic (cdf μ t) ∩ Ioo 0 1 = Ioc 0 (cdf μ t) := by ext u; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]; grind
    rw [eq,Real.volume_Ioc,sub_zero]

private theorem pair (δ : ℝ) (a b : Measure ℝ) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (h : ∀ t : ℝ, a (Iic t) ≤ b (Iic (t+δ))) :
    ∃ ρ : Measure (ℝ × ℝ), ρ.map Prod.fst = a ∧ ρ.map Prod.snd = b ∧ ∀ᵐ x ∂ρ, x.2-x.1 ≤ δ := by
  let f (u : ℝ) := (q a u,q b u)
  have hf : Measurable f := (meas a).prodMk (meas b)
  refine ⟨U.map f,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hf]; exact law a
  · rw [Measure.map_map measurable_snd hf]; exact law b
  apply (ae_map_iff hf.aemeasurable (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)).2
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with u hu
  have cmp (t : ℝ) : cdf a t ≤ cdf b (t+δ) := by
    rw [cdf_eq_real,cdf_eq_real]; exact ENNReal.toReal_mono (measure_ne_top b _) (h t)
  have hA := (q_le a hu (q a u)).1 le_rfl
  exact sub_le_iff_le_add'.2 ((q_le b hu _).2 (hA.trans (cmp _)))
end
end Percentile

open Percentile in
theorem solution (δ : ℝ) (hδ : 0 ≤ δ) (νa νb : Measure ℝ) [IsFiniteMeasure νa]
    (hmass : νa Set.univ = νb Set.univ)
    (hdom : ∀ t : ℝ, νa (Set.Iic t) ≤ νb (Set.Iic (t + δ))) :
    ∃ ρ : Measure (ℝ × ℝ), ρ.map Prod.fst = νa ∧ ρ.map Prod.snd = νb ∧
      ∀ᵐ p ∂ρ, p.2 - p.1 ≤ δ := by
  let M := νa univ
  have hM : M ≠ ⊤ := measure_ne_top νa univ
  by_cases h0 : M = 0
  · have ha : νa = 0 := Measure.measure_univ_eq_zero.mp h0
    have hb : νb = 0 := Measure.measure_univ_eq_zero.mp (hmass.symm.trans h0)
    exact ⟨0,by simp [ha],by simp [hb],by simp⟩
  let a := M⁻¹ • νa; let b := M⁻¹ • νb
  have : IsProbabilityMeasure a := ⟨by change M⁻¹ * M = 1; exact ENNReal.inv_mul_cancel h0 hM⟩
  have : IsProbabilityMeasure b := ⟨by change M⁻¹ * νb univ = 1; rw [← hmass]; exact ENNReal.inv_mul_cancel h0 hM⟩
  obtain ⟨r,ha,hb,hr⟩ := pair δ a b (fun t => mul_le_mul_right (hdom t) M⁻¹)
  refine ⟨M • r,?_,?_,?_⟩
  · rw [Measure.map_smul,ha]; simp [a,smul_smul,ENNReal.mul_inv_cancel h0 hM]
  · rw [Measure.map_smul,hb]; simp [b,smul_smul,ENNReal.mul_inv_cancel h0 hM]
  · exact Measure.ae_smul_measure hr M
