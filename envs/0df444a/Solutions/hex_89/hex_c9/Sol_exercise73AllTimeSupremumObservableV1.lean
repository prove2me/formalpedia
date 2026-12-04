-- Prove2me | solution 1 for exercise73AllTimeSupremumObservableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:17:15.056124+00:00
-- url     : https://prove2.me/submissions/ce4cdade-f0a2-488a-a9bd-88e75e251873

import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ V : Omega → ENNReal, AEMeasurable V P ∧
      (∀ᵐ w ∂P, (∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
        (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
        (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w)))) := by
  let V (w : Omega) : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (runningMaximum X (n:NNReal) w)
  have hm (n : ℕ) : AEMeasurable (fun w => runningMaximum X (n:NNReal) w) P :=
    Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX (fun _ => (n:NNReal)) aemeasurable_const
  refine ⟨V,AEMeasurable.iSup (fun n => (hm n).ennreal_ofReal),?_⟩
  filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw
  let f : NNReal → ℝ := fun t => X t w
  have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
  have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
    rcases (hw t).2 with e | h
    · subst t
      exact ⟨0,by simp⟩
    · exact h
  have hb (t : NNReal) : BddAbove (f '' Icc 0 t) := by
    obtain ⟨B,hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
    refine ⟨B,?_⟩
    rintro y ⟨a,ha,rfl⟩
    exact hB ⟨⟨a,ha⟩,rfl⟩
  have hrng : (range f).Nonempty := ⟨f 0,⟨0,rfl⟩⟩
  have htail (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w := by
    change ENNReal.ofReal x < ⨆ n : ℕ, ENNReal.ofReal (sSup (f '' Icc 0 (n:NNReal))) ↔ _
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨n,hn⟩
      have hn' : x < sSup (f '' Icc 0 (n:NNReal)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mp hn
      obtain ⟨y,⟨t,_,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (show (f '' Icc 0 (n:NNReal)).Nonempty from
        ⟨f 0,⟨0,⟨le_rfl,(by positivity)⟩,rfl⟩⟩) hn'
      exact ⟨t,hy⟩
    · rintro ⟨t,ht⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      refine ⟨n,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mpr ?_⟩
      exact ht.trans_le (le_csSup (hb n) ⟨t,⟨(by positivity),hn⟩,rfl⟩)
  have hfin : V w ≠ ⊤ ↔ BddAbove (range f) := by
    constructor
    · intro h
      refine ⟨(V w).toReal,?_⟩
      rintro _ ⟨t,rfl⟩
      change f t ≤ (V w).toReal
      by_contra! hn
      have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
      rw [ENNReal.ofReal_toReal h] at e
      exact lt_irrefl _ e
    · rintro ⟨x,hx⟩
      have hx0 : 0 ≤ x := by simpa [f,hz] using hx (mem_range_self (0:NNReal))
      have hle : V w ≤ ENNReal.ofReal x := by
        by_contra! hn
        obtain ⟨t,ht⟩ := (htail x hx0).mp hn
        exact (not_lt_of_ge (hx (mem_range_self t))) ht
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨htail,hfin,?_⟩
  intro h
  have hB := hfin.mp h
  have hnon : 0 ≤ sSup (range f) := by simpa [f,hz] using le_csSup hB (mem_range_self (0:NNReal))
  apply le_antisymm
  · by_contra! hn
    have hlt : ENNReal.ofReal (sSup (range f)) < V w := by
      rw [← ENNReal.ofReal_toReal h]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnon).mpr hn
    obtain ⟨t,ht⟩ := (htail _ hnon).mp hlt
    exact (not_lt_of_ge (le_csSup hB (mem_range_self t))) ht
  · apply csSup_le hrng
    rintro _ ⟨t,rfl⟩
    by_contra! hn
    have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
    rw [ENNReal.ofReal_toReal h] at e
    exact lt_irrefl _ e
