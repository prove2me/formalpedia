-- Prove2me | solution 1 for LeeYangGap.SpectralGap.log_combination_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:18.89027+00:00
-- url     : https://prove2.me/submissions/6f33f68a-9b25-44a0-a754-2bf1a59da103

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_b3.hex_f8.Thm_LeeYangGap_SpectralGap_log_partition_modulus
import Theorems.hex_68.hex_38.Thm_LeeYangGap_SpectralGap_logPartition_ray
import Theorems.hex_7d.hex_32.Thm_LeeYangGap_SpectralGap_reflection_vanishing
import Theorems.hex_73.hex_e4.Thm_LeeYangGap_SpectralGap_order_schwarz
import Theorems.hex_84.hex_6e.Thm_LeeYangGap_SpectralGap_partition_zero_free
import Theorems.hex_d6.hex_41.Thm_LeeYangGap_SpectralGap_partition_zero_pos
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

lemma LOGC_reflect_scale {n M : ℕ} (S : Finset (Fin n)) (m : ℕ) (z : ℂ) (y : LayerVariables n M) :
    reflectLayer S m (fun l => z * y l) = fun l => z * reflectLayer S m y l := by
  funext l; unfold reflectLayer; split_ifs <;> ring

lemma LOGC_reflect_norm {n M : ℕ} (S : Finset (Fin n)) (m : ℕ) (y : LayerVariables n M) (l : Location n M) :
    ‖reflectLayer S m y l‖ = ‖y l‖ := by
  unfold reflectLayer; split_ifs <;> simp

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (M : ℕ) (hM : 2 ≤ M)
    (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (hε : stepSize β M * h ≤ 2) :
    ‖logCombination B h β M S k‖ ≤
      64 * cStar B β / (stepSize β M * h) *
        Real.exp (-stepSize β M * h * layerDistance M k) := by
  set ε := stepSize β M with hεdef
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hεpos : 0 < ε := by rw [hεdef]; unfold stepSize; positivity
  have hεh : 0 < ε * h := mul_pos hεpos hh
  set ys : LayerVariables n M := starPoint h β with hys
  have hys_norm : ∀ l, ‖ys l‖ = Real.exp (-2 * ε * h) := by
    intro l
    simp only [hys, starPoint, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.exp_pos _)
  -- the four base points
  set w1 : LayerVariables n M := reflectLayer S 0 (reflectLayer S k ys) with hw1
  set w3 : LayerVariables n M := reflectLayer S 0 ys with hw3
  set w4 : LayerVariables n M := reflectLayer S k ys with hw4
  have hwn : ∀ w ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)), ∀ l, ‖w l‖ = Real.exp (-2 * ε * h) := by
    intro w hw l
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hw1, LOGC_reflect_norm, hw4, LOGC_reflect_norm, hys_norm]
    · exact hys_norm l
    · simp only [hw3, LOGC_reflect_norm, hys_norm]
    · simp only [hw4, LOGC_reflect_norm, hys_norm]
  set R : ℝ := Real.exp (2 * ε * h) with hR
  have hz0 := partition_zero_pos B β M
  -- zero-freeness along the ray
  have hZne : ∀ w ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)), ∀ z : ℂ, ‖z‖ < R →
      trotterPartition B β M (fun l => z * w l) ≠ 0 := by
    intro w hw z hz
    refine (partition_zero_free hn B hLY β hβ M hM1 (fun l => z * w l) ?_).2
    intro l
    rw [norm_mul, hwn w hw l]
    calc ‖z‖ * Real.exp (-2 * ε * h) < R * Real.exp (-2 * ε * h) := by
          gcongr
      _ = 1 := by rw [hR, ← Real.exp_add]; ring_nf; simp
  have hray : ∀ w ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)),
      DifferentiableOn ℂ (fun z : ℂ => logPartition B β M (fun l => z * w l)) (Metric.ball 0 R) ∧
      ∀ z : ℂ, ‖z‖ < R →
        Complex.exp (logPartition B β M (fun l => z * w l)) = trotterPartition B β M (fun l => z * w l) :=
    fun w hw => logPartition_ray B β M w R (hZne w hw) hz0.1 hz0.2
  have m1 : w1 ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)) := by simp
  have m2 : ys ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)) := by simp
  have m3 : w3 ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)) := by simp
  have m4 : w4 ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)) := by simp
  set Φ : LayerVariables n M → ℂ → ℂ := fun w z => logPartition B β M (fun l => z * w l) with hΦ
  set g : ℂ → ℂ := fun z => Φ w1 z + Φ ys z - Φ w3 z - Φ w4 z with hg
  obtain ⟨q, hq⟩ := reflection_vanishing B β S M hM k hk hkM ys
  set ρ : ℂ → ℂ := fun z => q.eval z * Complex.exp (-(Φ w3 z) - Φ w4 z) with hρ
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    (((hray w1 m1).1.add (hray ys m2).1).sub (hray w3 m3).1).sub (hray w4 m4).1
  have hρd : DifferentiableOn ℂ ρ (Metric.ball 0 R) := by
    refine (q.differentiable.differentiableOn).mul ?_
    exact ((((hray w3 m3).1.neg).sub (hray w4 m4).1)).cexp
  have hg0 : g 0 = 0 := by
    simp only [hg, hΦ, zero_mul]; ring
  have hexp : ∀ z ∈ Metric.ball (0 : ℂ) R, Complex.exp (g z) = 1 + z ^ layerDistance M k * ρ z := by
    intro z hz
    have hz' : ‖z‖ < R := by simpa using hz
    have e1 := (hray w1 m1).2 z hz'
    have e2 := (hray ys m2).2 z hz'
    have e3 := (hray w3 m3).2 z hz'
    have e4 := (hray w4 m4).2 z hz'
    have hv := hq z
    rw [LOGC_reflect_scale, LOGC_reflect_scale, LOGC_reflect_scale] at hv
    have e1' : Complex.exp (Φ w1 z) = trotterPartition B β M (fun l => z * w1 l) := e1
    have e2' : Complex.exp (Φ ys z) = trotterPartition B β M (fun l => z * ys l) := e2
    have e3' : Complex.exp (Φ w3 z) = trotterPartition B β M (fun l => z * w3 l) := e3
    have e4' : Complex.exp (Φ w4 z) = trotterPartition B β M (fun l => z * w4 l) := e4
    have hinv : Complex.exp (-(Φ w3 z) - Φ w4 z) * (Complex.exp (Φ w3 z) * Complex.exp (Φ w4 z)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; simp
    rw [e3', e4'] at hinv
    show Complex.exp (Φ w1 z + Φ ys z - Φ w3 z - Φ w4 z) =
      1 + z ^ layerDistance M k * (q.eval z * Complex.exp (-(Φ w3 z) - Φ w4 z))
    rw [show Φ w1 z + Φ ys z - Φ w3 z - Φ w4 z = (Φ w1 z + Φ ys z) + (-(Φ w3 z) - Φ w4 z) by ring,
      Complex.exp_add, Complex.exp_add, e1', e2']
    linear_combination Complex.exp (-(Φ w3 z) - Φ w4 z) * hv + hinv
  have hr1 : 1 ≤ Real.exp (ε * h) := Real.one_le_exp hεh.le
  have hrR : Real.exp (ε * h) < R := Real.exp_lt_exp.2 (by linarith)
  have bnd : ∀ w ∈ ({w1, ys, w3, w4} : Set (LayerVariables n M)), ∀ z : ℂ, ‖z‖ = Real.exp (ε * h) →
      ‖Φ w z‖ ≤ 16 * cStar B β / (ε * h) := by
    intro w hw z hz
    apply log_partition_modulus hn B hLY h hh β hβ M hM1 hε
    intro l
    rw [norm_mul, hz, hwn w hw l, ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [← hεdef]; nlinarith
  have hC : ∀ z : ℂ, ‖z‖ = Real.exp (ε * h) → ‖g z‖ ≤ 4 * (16 * cStar B β / (ε * h)) := by
    intro z hz
    have b1 := bnd w1 m1 z hz
    have b2 := bnd ys m2 z hz
    have b3 := bnd w3 m3 z hz
    have b4 := bnd w4 m4 z hz
    calc ‖g z‖ ≤ ‖Φ w1 z‖ + ‖Φ ys z‖ + ‖Φ w3 z‖ + ‖Φ w4 z‖ := by
          simp only [hg]
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ 4 * (16 * cStar B β / (ε * h)) := by linarith
  have key := order_schwarz g ρ R (Real.exp (ε * h)) (4 * (16 * cStar B β / (ε * h)))
    (layerDistance M k) hgd hρd hg0 hexp hr1 hrR hC
  have hg1 : logCombination B h β M S k = g 1 := by
    simp only [hg, hΦ, one_mul]
    rfl
  rw [hg1]
  refine key.trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, show -ε * h * (layerDistance M k : ℝ) = -((layerDistance M k : ℝ) * (ε * h)) by ring,
    Real.exp_neg]
  ring
