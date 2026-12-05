-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.rawPathInclusiveDepthObservable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:04:41.942622+00:00
-- url     : https://prove2.me/submissions/2b16fa99-f0ed-4fd1-afc1-014cb23af0ad

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- A countably constructed raw-path observable gives the depth down to an
    inclusive horizon for every applicable right-continuous path. -/
theorem solution :
    ∃ G : (ℝ≥0 → ℝ) × ℝ → ℝ, Measurable G ∧
      ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (∀ T : ℝ≥0, BddBelow {y : ℝ | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}) →
        ∀ R : ℝ, G (f,R) = -sInf {y : ℝ | ∃ t : ℝ≥0, t ≤ R.toNNReal ∧ y = f t} := by
  classical
  obtain ⟨Q, hQc, hQdense⟩ := exists_countable_dense ℝ≥0
  letI : Countable Q := hQc.to_subtype
  let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let U : ((ℝ≥0 → ℝ) × ℝ) → ℕ → ℝ≥0∞ := fun z n =>
    ⨆ s : Q, if (s : ℝ≥0) < z.2.toNNReal + δ n then ENNReal.ofReal (-z.1 s) else 0
  let G : (ℝ≥0 → ℝ) × ℝ → ℝ := fun z => (⨅ n, U z n).toReal
  refine ⟨G, ?_, ?_⟩
  · apply Measurable.ennreal_toReal
    apply Measurable.iInf
    intro n
    apply Measurable.iSup
    intro s
    have hs : MeasurableSet {z : (ℝ≥0 → ℝ) × ℝ | (s : ℝ≥0) < z.2.toNNReal + δ n} :=
      measurableSet_lt measurable_const (measurable_snd.real_toNNReal.add_const _)
    exact Measurable.ite hs
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply (s : ℝ≥0)).comp measurable_fst).neg)
      measurable_const
  · intro f hzero hf hB R
    let T := R.toNNReal
    let A : Set ℝ := {y | ∃ t : ℝ≥0, t ≤ T ∧ y = f t}
    let d : ℝ := -sInf A
    have hAz : (0 : ℝ) ∈ A := ⟨0,bot_le,hzero.symm⟩
    have hd : 0 ≤ d := neg_nonneg.mpr (csInf_le (hB T) hAz)
    have h_dlower : ∀ s : ℝ≥0, s ≤ T → -d ≤ f s := by
      intro s hs
      have h := csInf_le (hB T) (show f s ∈ A from ⟨s,hs,rfl⟩)
      simpa [d] using h
    have hLE (n : ℕ) : ENNReal.ofReal d ≤ U (f,R) n := by
      by_contra! hL
      let u : ℝ := (U (f,R) n).toReal
      have hfin : U (f,R) n ≠ ⊤ := ne_top_of_lt hL
      have hlt : u < d := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hL
        |>.trans_eq (ENNReal.toReal_ofReal hd)
      have hN : ∃ y ∈ A, y < -u := by
        by_contra! ha
        have h := le_csInf ⟨0,hAz⟩ ha
        dsimp [d] at hlt
        linarith
      obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := hN
      have hr : {s : ℝ≥0 | f s < -u} ∈ 𝓝[>] t :=
        nhdsWithin_mono _ Ioi_subset_Ici_self (hf t (Iio_mem_nhds hy))
      obtain ⟨v,hv,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
      have htd : t < T+δ n := ht.trans_lt (lt_add_of_pos_right _ (hδ n))
      obtain ⟨s,hsQ,hst,hsv⟩ := hQdense.exists_between (lt_min hv htd)
      have hs1 : s < T+δ n := hsv.trans_le (min_le_right _ _)
      have hs2 : f s < -u := hSub ⟨hst,hsv.trans_le (min_le_left _ _)⟩
      have hsU : ENNReal.ofReal (-f s) ≤ U (f,R) n := by
        simpa only [U, if_pos hs1] using
          (le_iSup (fun s : Q => if (s : ℝ≥0) < T + δ n then ENNReal.ofReal (-f s) else 0) ⟨s,hsQ⟩)
      have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
      have h' : ENNReal.ofReal (-f s) ≤ ENNReal.ofReal u := by
        rw [ENNReal.ofReal_toReal hfin]
        exact hsU
      have := (ENNReal.ofReal_le_ofReal_iff hu0).mp h'
      linarith
    have hGE : (⨅ n, U (f,R) n) ≤ ENNReal.ofReal d := by
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      have hεr : (0 : ℝ) < (ε : ℝ) := hε
      have hFT : -d - (ε : ℝ) < f T := by linarith [h_dlower T le_rfl]
      have hr : {s : ℝ≥0 | -d-(ε : ℝ) < f s} ∈ 𝓝[>] T :=
        nhdsWithin_mono _ Ioi_subset_Ici_self (hf T (Ioi_mem_nhds hFT))
      obtain ⟨v,hv,hSub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
      have hD : 0 < (v : ℝ) - T := sub_pos.mpr (show (T : ℝ) < v from hv)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hD
      have hn' : T + δ n < v := by
        change (T : ℝ) + (δ n : ℝ) < v
        push_cast [δ]
        linarith
      apply iInf_le_of_le n
      apply iSup_le
      intro s
      change (if (s : ℝ≥0) < T + δ n then ENNReal.ofReal (-f s) else 0) ≤ _
      by_cases hs : (s : ℝ≥0) < T + δ n
      · simp only [if_pos hs]
        have hfBound : -f s ≤ d+(ε : ℝ) := by
          by_cases hsT : (s : ℝ≥0) ≤ T
          · linarith [h_dlower s hsT]
          · have hh : -d-(ε : ℝ) < f s :=
              hSub (show (s : ℝ≥0) ∈ Ioo T v from ⟨lt_of_not_ge hsT,hs.trans hn'⟩)
            linarith only [hh]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hd ε.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal hfBound
      · simp [hs]
    have hEq : (⨅ n, U (f,R) n) = ENNReal.ofReal d := le_antisymm hGE (le_iInf hLE)
    change (⨅ n, U (f,R) n).toReal = d
    rw [hEq,ENNReal.toReal_ofReal hd]
