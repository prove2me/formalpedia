-- Prove2me | solution 1 for Noba2021.Bridges.clampedDropLocalLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:01:53.905791+00:00
-- url     : https://prove2.me/submissions/1d99fbff-0c7a-4a82-8d21-ebe69fc2e33b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (R f d : ℝ → ℝ) (a b β : ℝ) (ha : 0 < a) (hab : a < b) (hβ : 0 ≤ β)
    (hR : Antitone R) (hd : DensityOn f d (Ioo 0 b))
    (hDrop : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x ≤ y → R x-R y ≤ f x-f y) :
    LocallyLipschitzOn (Ioi 0) (fun u => β*R (min u a)) := by
  intro z hz
  let c := min z a
  have hc : c ∈ Ioo (0:ℝ) b := ⟨lt_min hz ha,(min_le_right _ _).trans_lt hab⟩
  obtain ⟨ε,C,hε,hC⟩ := hd.2.1 c hc
  let r := min ε (min z (min c (b-c)))
  have hr : 0 < r := lt_min hε (lt_min hz (lt_min hc.1 (sub_pos.mpr hc.2)))
  let B : ℝ≥0 := ⟨β*max 0 C,mul_nonneg hβ (le_max_left _ _)⟩
  let K := Metric.ball z r
  refine ⟨B,K,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr),?_⟩
  have hcL : LipschitzWith 1 (fun u : ℝ => min u a) :=
    (LipschitzWith.id.min_const a)
  have hcB (u : ℝ) (hu : u ∈ K) : min u a ∈ Ioo (c-r) (c+r) := by
    have H := hcL.dist_le_mul u z
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at H
    change dist u z < r at hu
    rw [Real.dist_eq] at hu
    have hh := abs_lt.mp (H.trans_lt hu)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hcI (w : ℝ) (hw : w ∈ Ioo (c-r) (c+r)) : w ∈ Ioo (0:ℝ) b := by
    have hr₁ : r ≤ c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr₂ : r ≤ b-c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hOrder (u v : ℝ) (hu : u ∈ K) (hv : v ∈ K) (h : u ≤ v) :
      |β*R (min v a)-β*R (min u a)| ≤ (B:ℝ)*|v-u| := by
    let x := min u a
    let y := min v a
    have hx : x ∈ Ioo (c-r) (c+r) := hcB u hu
    have hy : y ∈ Ioo (c-r) (c+r) := hcB v hv
    have hxy : x ≤ y := min_le_min h le_rfl
    have H := hDrop x ⟨(hcI x hx).1.le,min_le_right _ _⟩
      y ⟨(hcI y hy).1.le,min_le_right _ _⟩ hxy
    have hd' := (hd.2.2 x (hcI x hx) y (hcI y hy) hxy).2
    have hnorm : |f y-f x| ≤ max 0 C*|y-x| := by
      rw [hd',← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro w hw
      rw [uIoc_of_le hxy] at hw
      have hw' : w ∈ Ioo (c-r) (c+r) := ⟨hx.1.trans hw.1,hw.2.trans_lt hy.2⟩
      rw [Real.norm_eq_abs]
      exact (hC w ⟨hcI w hw',by
        have hrε : r ≤ ε := min_le_left _ _
        exact ⟨by linarith [hw'.1],by linarith [hw'.2]⟩⟩).trans (le_max_right _ _)
    change |β*R y-β*R x| ≤ (B:ℝ)*|v-u|
    have hnn : β*R y-β*R x ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hR hxy) hβ)
    rw [abs_of_nonpos hnn]
    have H' : f x-f y ≤ max 0 C*|y-x| := by
      calc
        f x-f y = -(f y-f x) := by ring
        _ ≤ _ := (neg_le_abs _).trans hnorm
    have hcomp := mul_le_mul_of_nonneg_left (H.trans H') hβ
    have hLip := hcL.dist_le_mul v u
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hLip
    have hLip' := mul_le_mul_of_nonneg_left hLip (show 0 ≤ (B:ℝ) from B.coe_nonneg)
    change (B:ℝ)*|y-x| ≤ (B:ℝ)*|v-u| at hLip'
    change (β*max 0 C)*|y-x| ≤ (β*max 0 C)*|v-u| at hLip'
    change -(β*R y-β*R x) ≤ (β*max 0 C)*|v-u|
    calc
      _ = β*(R x-R y) := by ring
      _ ≤ β*(max 0 C*|y-x|) := hcomp
      _ = (β*max 0 C)*|y-x| := by ring
      _ ≤ _ := hLip' 
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with h | h
  · simpa only [abs_sub_comm] using hOrder x y hx hy h
  · exact hOrder y x hy hx h
