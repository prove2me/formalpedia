-- Prove2me | solution 1 for Noba2021.Bridges.tripleAverageZeroOnOpenInterval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:32:16.898666+00:00
-- url     : https://prove2.me/submissions/d18bc627-49ae-4194-a075-6fbfd4629036

import Theorems.hex_c7.hex_3c.Thm_Noba2021_Bridges_tripleAverageLebesgueDifferentiation
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a : ℝ) (hf : LocallyIntegrableOn f (Ioi 0) volume)
    (h : ∀ x∈Ioo 0 a, ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
      A (A (A f)) x=0) :
    f =ᵐ[volume.restrict (Ioo 0 a)] (fun _ => 0) := by
  let c (n : ℕ) := 1/((n:ℝ)+1)
  let J (n : ℕ) := Icc (c n) (a-c n)
  let g (n : ℕ) := (J n).indicator f
  have hc (n : ℕ) : 0<c n := by unfold c; positivity
  have hg (n : ℕ) : Integrable (g n) volume := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact hf.integrableOn_compact_subset (fun y hy => (hc n).trans_le hy.1) isCompact_Icc
  have hc₀ : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let Q (f : ℝ → ℝ) (x ε : ℝ) : ℝ :=
    let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
    A (A (A f)) x
  have hAll : ∀ᵐ x ∂volume, ∀ n : ℕ, Tendsto (Q (g n) x) (𝓝[>] (0:ℝ)) (𝓝 (g n x)) :=
    ae_all_iff.mpr (fun n => Noba2021.Bridges.tripleAverageLebesgueDifferentiation (g n) (hg n).locallyIntegrable)
  change ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), f x=0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hAll] with x hx hx'
  have H := hc₀.eventually (gt_mem_nhds (show (0:ℝ) < min x (a-x) from lt_min hx'.1 (sub_pos.mpr hx'.2)))
  obtain ⟨n,hn⟩ := H.exists
  have hn' : c n<x ∧ x<a-c n := by
    exact ⟨hn.trans_le (min_le_left _ _),by linarith [hn.trans_le (min_le_right x (a-x))]⟩
  have hgx : g n x=f x := indicator_of_mem (show x∈J n from ⟨hn'.1.le,hn'.2.le⟩) _
  have hC : Q (g n) x =ᶠ[𝓝[>] (0:ℝ)] Q f x := by
    have H₀ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε<(a-c n-x)/6 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [hn'.2]))
    filter_upwards [self_mem_nhdsWithin,H₀] with ε hε he
    have hp : 0<ε := hε
    have hh : ε≤2*ε := by linarith
    let A (k : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, k (y+s))/ε
    change A (A (A (g n))) x=A (A (A f)) x
    unfold A
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hh] at hs
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hh] at ht
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hh] at hu
    have hJ : x+s+t+u∈J n := ⟨by linarith [hs.1,ht.1,hu.1,hn'.1],by linarith [hs.2,ht.2,hu.2]⟩
    exact indicator_of_mem hJ _
  have hz : Tendsto (Q f x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' ((h x hx').mono fun _ hz => hz.symm)
  exact hgx.symm.trans (tendsto_nhds_unique (hx n) (hz.congr' hC.symm))
