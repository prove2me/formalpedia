-- Prove2me | solution 1 for Noba2021.Bridges.finiteVerificationFromUniformStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:26:41.306522+00:00
-- url     : https://prove2.me/submissions/336893f6-1aae-4595-8af4-e4362814bf71

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ff.hex_8d.Thm_Noba2021_Bridges_finiteVerificationFromEventualGrid
import Theorems.hex_78.hex_f7.Thm_Noba2021_Bridges_discountedMeshError
import Theorems.hex_55.hex_b5.Thm_Noba2021_Bridges_discountedStepFromUniformGenerator
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β : ℝ) (hq : 0 ≤ q) (hβ : 0 ≤ β) (π : Policy Ω) (hπ : Admissible M q x π)
    (w : ℝ → ℝ) (hw : Slopes w β) (T : ℝ≥0) (e : ℝ → ℝ)
    (he : ∀ t, 0 ≤ e t) (hErr : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → ∀ y ≥ 0,
      (∫ ω, w (y+M.X t ω) ∂P)-w y ≤ (t:ℝ)*(q*w y+e t)) :
    let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ),
      ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure (fun u => A u ω)) ∂P
    V π.L < ⊤ ∧ V π.R < ⊤ ∧
      (V π.L).toReal-β*(V π.R).toReal + Real.exp (-q*(T:ℝ))*w 0 ≤ w x := by
  let C := |w 0|
  let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let E (n : ℕ) := δ n*e (δ n)+C*(Real.exp (q*δ n)-(1+q*δ n))
  have hC : 0 ≤ C := abs_nonneg _
  have hmin (y : ℝ) (hy : 0 ≤ y) : -C ≤ w y := by
    have H := (hw 0 y hy).1
    have Hz := neg_abs_le (w 0)
    change -|w 0| ≤ w y
    linarith
  obtain ⟨hE,hEL⟩ := Noba2021.Bridges.discountedMeshError q C hq hC T e he hErr
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  let d (n : ℕ) := T/((n:ℝ≥0)+1)
  have heq (n : ℕ) : (d n:ℝ)=δ n := by simp [d,δ]
  apply Noba2021.Bridges.finiteVerificationFromEventualGrid M hM q x β hq hβ π hπ w hw T E hE hEL
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  intro y hy
  by_cases hd0 : d n=0
  · have H0 : δ n=0 := by rw [← heq,hd0,NNReal.coe_zero]
    change (∫ ω, w (y+M.X (d n) ω) ∂P) ≤ Real.exp (q*δ n)*(w y+E n)
    simp [hd0,H0,E,M.levy.start_zero]
  · have h1 : d n≤1 := by exact_mod_cast (show (d n:ℝ)≤1 from (heq n).trans_le hn.le)
    have hPos : 0<d n := pos_iff_ne_zero.mpr hd0
    have H (z : ℝ) (hz : 0≤z) :=
      hStep (d n) hPos h1 z hz
    simp_rw [heq n] at H
    exact (Noba2021.Bridges.discountedStepFromUniformGenerator
      (fun z => ∫ ω, w (z+M.X (d n) ω) ∂P) w q (δ n) (e (δ n)) C hq
      (by unfold δ; positivity) (he _) hC hmin H).2 y hy
