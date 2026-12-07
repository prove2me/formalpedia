-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:47:28.878139+00:00
-- url     : https://prove2.me/submissions/6699662b-4608-441e-a1db-1bf9e12cdbc4

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hm : Measurable (fun s : ℝ => Y s.toNNReal w)) (u : Mass) :
    Clock.inverse (Clock.occupation Y w) u < ⊤ ↔ u < Progeny.total Y w := by
  let f := fun s : ℝ => Y s.toNNReal w
  let g := fun n : ℕ => (Icc (0 : ℝ) n).indicator f
  have hg (n : ℕ) : Measurable (g n) := hm.indicator measurableSet_Icc
  have hmono : Monotone g := by
    intro n m hnm s
    exact indicator_le_indicator_of_subset (Icc_subset_Icc_right (by exact_mod_cast hnm))
      (fun _ => zero_le) s
  have hpoint (s : ℝ) : (⨆ n, g n s) = (Ici (0 : ℝ)).indicator f s := by
    by_cases hs : 0 ≤ s
    · obtain ⟨n,hn⟩ := exists_nat_ge s
      apply le_antisymm
      · refine iSup_le fun m => ?_
        exact indicator_le_indicator_of_subset Icc_subset_Ici_self (fun _ => zero_le) s
      · rw [indicator_of_mem (show s ∈ Ici (0 : ℝ) from hs)]
        have hm : s ∈ Icc (0 : ℝ) (n : ℝ) := ⟨hs,hn⟩
        exact le_iSup_of_le n (by rw [show g n s = f s from indicator_of_mem hm f])
    · have H (n : ℕ) : s ∉ Icc (0 : ℝ) n := fun h => hs h.1
      simp only [g,indicator_of_notMem (show s ∉ Ici (0 : ℝ) from hs),
        indicator_of_notMem (H _),iSup_const]
  have hsum : Progeny.total Y w = ⨆ n : ℕ, Clock.occupation Y w (n : Time) := by
    change (∫⁻ s in Ici (0 : ℝ), f s ∂volume) = _
    rw [← lintegral_indicator measurableSet_Ici]
    have H : (∫⁻ s, (Ici (0 : ℝ)).indicator f s ∂volume) = ∫⁻ s, ⨆ n, g n s ∂volume :=
      lintegral_congr fun s => (hpoint s).symm
    rw [H,lintegral_iSup hg hmono]
    congr 1
    funext n
    rw [show g n = _ from rfl,lintegral_indicator measurableSet_Icc]
    simp only [Clock.occupation,NNReal.coe_natCast,f]
  have hbound (t : Time) : Clock.occupation Y w t ≤ Progeny.total Y w :=
    lintegral_mono_set Icc_subset_Ici_self
  unfold Clock.inverse
  constructor
  · intro h
    by_contra! hn
    have hE : {t : Mass | t ≠ ⊤ ∧ u < Clock.occupation Y w t.toNNReal} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact ht.2.not_ge ((hbound _).trans hn)
    rw [hE,sInf_empty] at h
    exact (lt_irrefl _ h)
  · intro h
    rw [hsum,lt_iSup_iff] at h
    obtain ⟨n,hn⟩ := h
    have he : ((n : Time) : Mass) ∈ {t : Mass | t ≠ ⊤ ∧ u < Clock.occupation Y w t.toNNReal} :=
      ⟨ENNReal.coe_ne_top,by simpa using hn⟩
    exact (sInf_le he).trans_lt ENNReal.coe_lt_top
