-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_controlled_cadlag_cutoff_kernel_stopped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:55:12.745414+00:00
-- url     : https://prove2.me/submissions/f6175876-4a9a-4429-b5f1-3c4b3045d1d2

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Theorems.hex_8b.hex_30.Thm_Kyprianou_Ch04_ito43_cutoff_finite_large_support
import Theorems.hex_8f.hex_9b.Thm_Kyprianou_Ch04_ito43_cutoff_finite_locator_geometry
import Theorems.hex_6f.hex_a7.Thm_Kyprianou_Ch04_ito43_cutoff_clipped_no_spurious
import Theorems.hex_23.hex_7b.Thm_Kyprianou_Ch04_ito43_cutoff_finite_series_reindex
import Theorems.hex_51.hex_a3.Thm_Kyprianou_Ch04_ito43_cutoff_selected_cell_near
import Theorems.hex_35.hex_82.Thm_AvramDividend_Classical_avram_p2_h_cadlag_right_closed_grid_cell_locator_unique
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (X XL Y YL : NNReal → ℝ)
    (hCad : IsCadlag X)
    (hXL : ∀ s : NNReal, 0 < s →
      Tendsto X (nhdsWithin s (Iio s)) (nhds (XL s)))
    (hYL : ∀ s : NNReal, 0 < s →
      Tendsto Y (nhdsWithin s (Iio s)) (nhds (YL s)))
    (K : NNReal → ℝ → ℝ → ℝ)
    (hK : Continuous (fun p : NNReal × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (r : ℝ) (hr : 0 < r)
    (hzero : ∀ s y z, |z| ≤ r → K s y z = 0)
    (T τ : NNReal) (hτ : τ ≤ T) :
    let u : ℕ → ℕ → NNReal := fun n k => T * (k : NNReal) / (n : NNReal)
    let g : ℕ → ℕ → NNReal := fun n k => min τ (u n k)
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      K (u n k) (Y (u n k)) (X (g n (k+1))-X (g n k))) atTop
      (nhds (∑' s : Ioc (0 : NNReal) τ, K s.1 (YL s.1) (X s.1-XL s.1))) := by
  classical
  intro u g
  let Q : Set NNReal := {s | 0 < s ∧ s ≤ τ ∧ r ≤ |X s-XL s|}
  have hf : Q.Finite :=
    Kyprianou.Ch04.ito43_cutoff_finite_large_support X XL hCad hXL τ r hr
  let S := hf.toFinset
  have hS (s : NNReal) : s ∈ S ↔ 0 < s ∧ s ≤ τ ∧ r ≤ |X s-XL s| := by
    simp [S,Q]
  obtain ⟨j,hj,hi⟩ := Kyprianou.Ch04.ito43_cutoff_finite_locator_geometry T S
    (fun s hs => ⟨((hS s).mp hs).1,((hS s).mp hs).2.1.trans hτ⟩)
  have hsp := Kyprianou.Ch04.ito43_cutoff_clipped_no_spurious X XL hCad hXL T r hr
  let C : ℕ → ℕ → ℝ := fun n k => K (u n k) (Y (u n k)) (X (g n (k+1))-X (g n k))
  let A : NNReal → ℝ := fun s => K s (YL s) (X s-XL s)
  have hgrid : ∀ᶠ n in atTop, (∑ k ∈ Finset.range n, C n k) =
      ∑ s ∈ S, C n (j s n) := by
    filter_upwards [hj,hi,hsp] with n hn hin hlarge
    have hsub : S.image (fun s => j s n) ⊆ Finset.range n := by
      intro k hk
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hn s hs).1
    rw [← Finset.sum_image hin]
    symm
    apply Finset.sum_subset hsub
    intro k hk hnot
    by_contra hz
    have hd : r < |X (g n (k+1))-X (g n k)| := by
      by_contra h
      exact hz (hzero _ _ _ (le_of_not_gt h))
    obtain ⟨s,ha,hb,hs⟩ := hlarge τ hτ k (Finset.mem_range.mp hk) hd.le
    change min τ (u n k) < s at ha
    change s ≤ min τ (u n (k+1)) at hb
    have hs0 : 0 < s := (zero_le : (0:NNReal) ≤ min τ (u n k)).trans_lt ha
    have hsτ : s ≤ τ := hb.trans (min_le_left _ _)
    have hmem := (hS s).mpr ⟨hs0,hsτ,hs⟩
    have htk : u n k < τ := by
      by_contra h
      rw [min_eq_left (le_of_not_gt h)] at ha
      exact (not_lt_of_ge (hb.trans (min_le_left _ _))) ha
    have hak : u n k < s := by simpa only [min_eq_right htk.le] using ha
    have hbk : s ≤ u n (k+1) := hb.trans (min_le_right _ _)
    have hu_eq (i : ℕ) : u n i = (i:NNReal)*(T/(n:NNReal)) := by
      dsimp [u]
      ring
    have hL := (hn s hmem).2.1
    have hR := (hn s hmem).2.2
    change u n (j s n) < s at hL
    change s ≤ u n (j s n+1) at hR
    rw [hu_eq] at hak hbk hL hR
    have heq : k = j s n :=
      AvramDividend.Classical.avram_p2_h_cadlag_right_closed_grid_cell_locator_unique
        (T/(n:NNReal)) s k (j s n) hak hbk hL hR
    exact hnot (Finset.mem_image.mpr ⟨s,hmem,heq.symm⟩)
  have hjump : (∑' s : Ioc (0 : NNReal) τ, A s) = ∑ s ∈ S, A s := by
    have hh := Kyprianou.Ch04.ito43_cutoff_finite_series_reindex A τ S
      (fun s hs => ⟨((hS s).mp hs).1,((hS s).mp hs).2.1⟩)
      (fun s hs ht hn => hzero _ _ _ (le_of_not_ge
        (fun h => hn ((hS s).mpr ⟨hs,ht,h⟩)))) τ le_rfl
    rw [hh]
    apply Finset.sum_congr rfl
    intro s hs
    rw [if_pos ((hS s).mp hs).2.1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / ((S.card : ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsingle (s : NNReal) (hs : s ∈ S) :
      ∀ᶠ n in atTop, |C n (j s n)-A s| < δ := by
    have hs0 := ((hS s).mp hs).1
    have hsτ := ((hS s).mp hs).2.1
    obtain ⟨d,hd,hKnear⟩ := Metric.continuousAt_iff.mp
      (hK.continuousAt (x := (s,YL s,X s-XL s))) δ hδ
    obtain ⟨dl,hdl,hLnear⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hXL s hs0) (d/3) (by positivity)
    obtain ⟨dy,hdy,hYnear⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hYL s hs0) (d/3) (by positivity)
    obtain ⟨dr,hdr,hRnear⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hCad s).1.tendsto (d/3) (by positivity)
    have hgeo := Kyprianou.Ch04.ito43_cutoff_selected_cell_near T s (j s)
      (hj.mono fun n hn => hn s hs)
      (min d (min dl (min dy dr))) (lt_min hd (lt_min hdl (lt_min hdy hdr)))
    filter_upwards [hgeo] with n hn
    let a := u n (j s n)
    let b := u n (j s n+1)
    obtain ⟨ha,hb,hnear⟩ := hn
    change |K a (Y a) (X (min τ b)-X (min τ a))-K s (YL s) (X s-XL s)| < δ
    rw [min_eq_right (ha.le.trans hsτ)]
    have hda := hnear a ⟨le_rfl,ha.le.trans hb⟩
    have hdb := hnear (min τ b) ⟨ha.le.trans (le_min hsτ hb),min_le_right _ _⟩
    have hXa := hLnear ha (hda.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hYa := hYnear ha (hda.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hXb := hRnear (le_min hsτ hb)
      (hdb.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.dist_eq] at hXa hXb hYa
    have hdiff : |(X (min τ b)-X a)-(X s-XL s)| < d := by
      have hEq : (X (min τ b)-X a)-(X s-XL s) =
        (X (min τ b)-X s)-(X a-XL s) := by ring
      rw [hEq]
      have htri := abs_sub_le (X (min τ b)-X s) 0 (X a-XL s)
      simp only [sub_zero,zero_sub,abs_neg] at htri
      linarith
    have hp : dist (a,Y a,X (min τ b)-X a) (s,YL s,X s-XL s) < d := by
      rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
      exact ⟨hda.trans_le (min_le_left _ _),
        by rw [Real.dist_eq]; linarith, by simpa only [Real.dist_eq] using hdiff⟩
    simpa only [Real.dist_eq] using hKnear hp
  have hall := (eventually_all_finset S).mpr hsingle
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hall.and hgrid)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨h1,h2⟩ := hN n hn
  change dist (∑ k ∈ Finset.range n, C n k) (∑' s : Ioc (0 : NNReal) τ, A s) < ε
  rw [Real.dist_eq,h2,hjump,← Finset.sum_sub_distrib]
  calc
    |∑ s ∈ S, (C n (j s n)-A s)| ≤
      ∑ s ∈ S, |C n (j s n)-A s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ S, δ := Finset.sum_le_sum (fun s hs => (h1 s hs).le)
    _ = (S.card : ℝ)*δ := by simp
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
