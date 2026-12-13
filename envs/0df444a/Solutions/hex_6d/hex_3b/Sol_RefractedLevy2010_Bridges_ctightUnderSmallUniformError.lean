-- Prove2me | solution 1 for RefractedLevy2010.Bridges.ctightUnderSmallUniformError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:59.857856+00:00
-- url     : https://prove2.me/submissions/55a700b7-8b2a-4d98-bd76-118e092db671

import Mathlib
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight

open MeasureTheory Filter Set BellWilliams2001.ThresholdPolicy RankBasedSDI.LoadBalancing
open scoped ENNReal Topology BigOperators
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (X Y : ℕ → Ω → ℝ → Fin m → ℝ)
    (hX : IsCTight P X)
    (hErr : ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ, 0 < e →
      Tendsto (fun n => P {ω | ENNReal.ofReal e < supDist (Y n ω) (X n ω) t}) atTop (𝓝 0)) :
    IsCTight P Y := by
  have hD (f g : ℝ → Fin m → ℝ) (t u : ℝ) (hu : u ∈ Icc 0 t) :
      ENNReal.ofReal (∑ i,|f u i-g u i|) ≤ supDist f g t := by
    unfold supDist
    exact le_iSup_of_le u (le_iSup (fun _ : u ∈ Icc 0 t => ENNReal.ofReal (∑ i,|f u i-g u i|)) hu)
  have hW (g : ℝ → Fin m → ℝ) (t d u s : ℝ)
      (h : u ∈ Icc 0 t ∧ s ∈ Icc 0 t ∧ |u-s| ≤ d) :
      ENNReal.ofReal (∑ i,|g u i-g s i|) ≤ modulus g t d := by
    unfold modulus
    exact le_iSup_of_le u (le_iSup_of_le s (le_iSup (fun _ : u ∈ Icc 0 t ∧ s ∈ Icc 0 t ∧ |u-s| ≤ d => ENNReal.ofReal (∑ i,|g u i-g s i|)) h))
  have hSup (f g : ℝ → Fin m → ℝ) (t : ℝ) :
      supDist f (fun _ _ => 0) t ≤ supDist f g t+supDist g (fun _ _ => 0) t := by
    apply iSup_le
    intro u
    apply iSup_le
    intro hu
    calc
      _ ≤ ENNReal.ofReal (∑ i,|f u i-g u i|+∑ i,|g u i-0|) := ENNReal.ofReal_le_ofReal (by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i hi
        exact abs_sub_le (f u i) (g u i) 0)
      _ = _ + _ := ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
        (Finset.sum_nonneg fun i _ => abs_nonneg _)
      _ ≤ _ := add_le_add (hD f g t u hu) (hD g (fun _ _ => 0) t u hu)
  have hMod (f g : ℝ → Fin m → ℝ) (t d : ℝ) :
      modulus f t d ≤ modulus g t d + (supDist f g t+supDist f g t) := by
    apply iSup_le
    intro u
    apply iSup_le
    intro s
    apply iSup_le
    intro h
    rcases h with ⟨hu,hs,hus⟩
    have hsum : (∑ i, |f u i-f s i|) ≤ (∑ i, |g u i-g s i|) +
           ((∑ i, |f u i-g u i|)+(∑ i, |f s i-g s i|)) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have C := (abs_sub_le (f u i) (g u i) (f s i)).trans
        (add_le_add_right (abs_sub_le (g u i) (g s i) (f s i)) _)
      rw [abs_sub_comm (g s i) (f s i)] at C
      linarith
    have hN (g₁ g₂ : Fin m → ℝ) : 0 ≤ (∑ i, |g₁ i-g₂ i|) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have he := ENNReal.ofReal_le_ofReal hsum
    rw [ENNReal.ofReal_add (hN _ _) (add_nonneg (hN _ _) (hN _ _)),
      ENNReal.ofReal_add (hN _ _) (hN _ _)] at he
    exact he.trans (add_le_add (hW g t d u s ⟨hu,hs,hus⟩)
      (add_le_add (hD f g t u hu) (hD f g t s hs)))
  constructor
  · intro t ht η hη
    obtain ⟨K,hK⟩ := hX.1 t ht (η/2) (by positivity)
    have hA : ∀ᶠ n in atTop, P {ω | ENNReal.ofReal 1 < supDist (Y n ω) (X n ω) t} ≤ ENNReal.ofReal (η/2) :=
      (((tendsto_order.mp (hErr t ht 1 zero_lt_one)).2 _ (ENNReal.ofReal_pos.mpr (by positivity))).mono
        (fun _ h => h.le))
    refine ⟨max K 0+1,?_⟩
    filter_upwards [hK,hA] with n hn ha
    let A : Set Ω := {ω | ENNReal.ofReal K < supDist (X n ω) (fun _ _ => 0) t}
    let B : Set Ω := {ω | ENNReal.ofReal 1 < supDist (Y n ω) (X n ω) t}
    have H : {ω | ENNReal.ofReal (max K 0+1) < supDist (Y n ω) (fun _ _ => 0) t} ⊆ A ∪ B := by
      intro ω Hω
      by_contra HH
      have HH' := not_or.mp HH
      have h1 : supDist (X n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K := le_of_not_gt HH'.1
      have h2 : supDist (Y n ω) (X n ω) t ≤ ENNReal.ofReal 1 := le_of_not_gt HH'.2
      change ENNReal.ofReal (max K 0+1) < supDist (Y n ω) (fun _ _ => 0) t at Hω
      apply Hω.not_ge
      rw [ENNReal.ofReal_add (le_max_right _ _) zero_le_one,add_comm]
      exact (hSup _ _ _).trans (add_le_add h2 (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
    calc
      _ ≤ P (A ∪ B) := measure_mono H
      _ ≤ P A+P B := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := add_le_add hn ha
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · intro t ht ε hε η hη
    obtain ⟨d,hd,hdX⟩ := hX.2 t ht (ε/2) (by positivity) (η/2) (by positivity)
    have he : ∀ᶠ n in atTop, P {ω | ENNReal.ofReal (ε/4) < supDist (Y n ω) (X n ω) t} ≤
        ENNReal.ofReal (η/2) :=
      (((tendsto_order.mp (hErr t ht (ε/4) (by positivity))).2 _ (ENNReal.ofReal_pos.mpr (by positivity))).mono
        (fun _ h => h.le))
    refine ⟨d,hd,?_⟩
    filter_upwards [hdX,he] with n hn hh
    let A : Set Ω := {ω | ENNReal.ofReal (ε/2) < modulus (X n ω) t d}
    let B : Set Ω := {ω | ENNReal.ofReal (ε/4) < supDist (Y n ω) (X n ω) t}
    have H : {ω | ENNReal.ofReal ε < modulus (Y n ω) t d} ⊆ A ∪ B := by
      intro ω Hω
      by_contra HH
      have HH' := not_or.mp HH
      have h1 : modulus (X n ω) t d ≤ ENNReal.ofReal (ε/2) := le_of_not_gt HH'.1
      have h2 : supDist (Y n ω) (X n ω) t ≤ ENNReal.ofReal (ε/4) := le_of_not_gt HH'.2
      change ENNReal.ofReal ε < modulus (Y n ω) t d at Hω
      apply Hω.not_ge
      calc
        _ ≤ _ := (hMod _ _ _ _).trans (add_le_add h1 (add_le_add h2 h2))
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    calc
      _ ≤ P (A ∪ B) := measure_mono H
      _ ≤ P A+P B := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := add_le_add hn hh
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
