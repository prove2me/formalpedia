-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.progeny_mesh_cumulant_band
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T19:49:39.604575+00:00
-- url     : https://prove2.me/submissions/bc4dc23a-8a6e-4f0c-913d-c56acd746d17

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_14.hex_74.Thm_Kyprianou_Ch10_Grey_branching_discounted_mesh_root_bounds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hm : ∀ h : Time, Monotone (u h))
    (hk : T.killing = 0) (q r c a b d : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (hca : c < a) (ha : a < r)
    (hb : r < b) (hbd : b < d) :
    ∃ ε η : Time, 0 < ε ∧ 0 < η ∧
      ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ,
        let F := fun z : Time => q*h + (u h z).toNNReal
        let z := (F^[n]) (q*h)
        (u s z).toNNReal ≤ d ∧
          (a ≤ (n : Time)*(ε*h) → c ≤ (u s z).toNNReal) := by
  obtain ⟨ε,η₀,hε,hη₀,hBounds⟩ :=
    branching_discounted_mesh_root_bounds T u hu hm hk q r a b hq hr ha hb
  have hRight (z : Time) : Tendsto (fun s : ℝ => u s z)
      (nhdsWithin 0 (Ici 0)) (nhds (z : ℝ)) := by
    simpa only [hu.1 z] using (hu.2 0 le_rfl z).2.continuousWithinAt.tendsto
  have hca' : (c : ℝ) < (a : ℝ) := by exact_mod_cast hca
  have hbd' : (b : ℝ) < (d : ℝ) := by exact_mod_cast hbd
  obtain ⟨l,hl,hL⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hRight a) (Ioi_mem_nhds hca') :
      {s : ℝ | (c : ℝ) < u s a} ∈ nhdsWithin 0 (Ici 0))
  obtain ⟨k,hk',hK⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hRight b) (Iio_mem_nhds hbd') :
      {s : ℝ | u s b < (d : ℝ)} ∈ nhdsWithin 0 (Ici 0))
  let η := min η₀ (min l.toNNReal k.toNNReal)
  have hη : 0 < η := lt_min hη₀ (lt_min (Real.toNNReal_pos.mpr hl) (Real.toNNReal_pos.mpr hk'))
  refine ⟨ε,η,hε,hη,?_⟩
  intro h s hh hhη hsh n
  let F := fun z : Time => q*h + (u h z).toNNReal
  have hFm : Monotone F := fun _ _ hij => add_le_add le_rfl (Real.toNNReal_mono (hm h hij))
  have hsη : s < η := hsh.trans_lt hhη
  have hsL : (s : ℝ) < l := by
    have H := hsη.trans_le ((min_le_right _ _).trans (min_le_left _ _) :
      η ≤ l.toNNReal)
    have H' : (s : ℝ) < (l.toNNReal : ℝ) := by exact_mod_cast H
    simpa only [Real.coe_toNNReal _ hl.le] using H'
  have hsK : (s : ℝ) < k := by
    have H := hsη.trans_le ((min_le_right _ _).trans (min_le_right _ _) :
      η ≤ k.toNNReal)
    have H' : (s : ℝ) < (k.toNNReal : ℝ) := by exact_mod_cast H
    simpa only [Real.coe_toNNReal _ hk'.le] using H'
  have hLow : c ≤ (u s a).toNNReal := by
    have H : (c : ℝ) < u s a := hL (show (s : ℝ) ∈ Metric.ball 0 l ∩ Ici 0 from
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg s.coe_nonneg] using hsL,
        s.coe_nonneg⟩)
    exact (by simpa using Real.toNNReal_mono (show (c : ℝ) ≤ u s a from H.le))
  have hUp : (u s b).toNNReal ≤ d := by
    have H : u s b < (d : ℝ) := hK (show (s : ℝ) ∈ Metric.ball 0 k ∩ Ici 0 from
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg s.coe_nonneg] using hsK,
        s.coe_nonneg⟩)
    exact (by simpa using Real.toNNReal_mono (show u s b ≤ (d : ℝ) from H.le))
  have hStep := hBounds h hh (hhη.trans_le (min_le_left _ _))
  refine ⟨?_,?_⟩
  · apply le_trans _ hUp
    apply Real.toNNReal_mono
    apply hm s
    have H : (F^[n]) (q*h) ≤ (F^[n]) (F 0) :=
      (hFm.iterate n) (le_add_of_nonneg_right zero_le)
    exact H.trans (by simpa only [Function.iterate_succ_apply] using (hStep (n+1)).2)
  · intro hn
    apply hLow.trans
    apply Real.toNNReal_mono
    apply hm s
    have H : a ≤ (F^[n]) 0 := by simpa [min_eq_left hn] using (hStep n).1
    exact H.trans ((hFm.iterate n) zero_le)
