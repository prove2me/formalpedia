-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:18:27.44893+00:00
-- url     : https://prove2.me/submissions/d134157d-032c-4972-ad47-d472f0a22220

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
open Set
open scoped Topology

private theorem level_compact {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (c : ℝ) :
    IsCompact (Icc (0 : ℝ) T ∩ f ⁻¹' {c}) := by
  obtain ⟨C, hC, hEq⟩ := (continuousOn_iff_isClosed.mp hf) {c} isClosed_singleton
  rw [inter_comm, hEq]
  exact isCompact_Icc.of_isClosed_subset (hC.inter isClosed_Icc) inter_subset_right

/-- A continuous real path crossing a strip admits an interval from its
last visit to the lower edge to its first visit to the upper edge, on
which the entire path stays in the strip. -/
theorem solution (f : ℝ → ℝ) {T a b : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h₀ : f 0 ≤ a) (hab : a < b) (hT' : b ≤ f T) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ f s = a ∧ f t = b ∧
      ∀ r ∈ Icc s t, f r ∈ Icc a b := by
  have hbne : (Icc (0 : ℝ) T ∩ f ⁻¹' {b}).Nonempty := by
    obtain ⟨t, ht, htb⟩ := intermediate_value_Icc hT hf
      (show b ∈ Icc (f 0) (f T) from ⟨h₀.trans hab.le,hT'⟩)
    exact ⟨t,ht,htb⟩
  obtain ⟨t,htmin⟩ := (level_compact hf b).exists_isLeast hbne
  have ht0 : 0 ≤ t := htmin.1.1.1
  have htT : t ≤ T := htmin.1.1.2
  have hft : f t = b := htmin.1.2
  have hftC : ContinuousOn f (Icc 0 t) := hf.mono (Icc_subset_Icc le_rfl htT)
  have hane : (Icc (0 : ℝ) t ∩ f ⁻¹' {a}).Nonempty := by
    obtain ⟨s,hs,hsa⟩ := intermediate_value_Icc ht0 hftC
      (show a ∈ Icc (f 0) (f t) from ⟨h₀,by rw [hft]; exact hab.le⟩)
    exact ⟨s,hs,hsa⟩
  obtain ⟨s,hsmax⟩ := (level_compact hftC a).exists_isGreatest hane
  have hs0 : 0 ≤ s := hsmax.1.1.1
  have hst : s ≤ t := hsmax.1.1.2
  have hfs : f s = a := hsmax.1.2
  have hsl : s < t := lt_of_le_of_ne hst (fun he => hab.ne (hfs.symm.trans (he ▸ hft)))
  refine ⟨s,t,hs0,hsl,htT,hfs,hft,?_⟩
  intro r hr
  have hr0 : 0 ≤ r := hs0.trans hr.1
  refine ⟨?_,?_⟩
  · by_contra hn
    have hc := hftC.mono (Icc_subset_Icc hr0 le_rfl)
    obtain ⟨z,hz,hza⟩ := intermediate_value_Icc hr.2 hc
      (show a ∈ Icc (f r) (f t) from ⟨(lt_of_not_ge hn).le,by rw [hft]; exact hab.le⟩)
    have hzs : z ≤ s := hsmax.2 ⟨⟨hr0.trans hz.1,hz.2⟩,hza⟩
    have heq : r = s := hr.1.antisymm (hz.1.trans hzs) |> Eq.symm
    exact hn (by rw [heq,hfs])
  · by_contra hn
    have hc := hftC.mono (Icc_subset_Icc le_rfl hr.2)
    obtain ⟨z,hz,hzb⟩ := intermediate_value_Icc hr0 hc
      (show b ∈ Icc (f 0) (f r) from ⟨h₀.trans hab.le,(lt_of_not_ge hn).le⟩)
    have htz : t ≤ z := htmin.2 ⟨⟨hz.1,hz.2.trans (hr.2.trans htT)⟩,hzb⟩
    have heq : r = t := hr.2.antisymm (htz.trans hz.2)
    exact hn (by rw [heq,hft])
