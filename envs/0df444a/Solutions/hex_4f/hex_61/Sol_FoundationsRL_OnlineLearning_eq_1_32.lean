-- Prove2me | solution 1 for FoundationsRL.OnlineLearning.eq_1_32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:21.719273+00:00
-- url     : https://prove2.me/submissions/c3c23f65-5911-409d-a076-20b86405c8af

import Mathlib
import Definitions.hex_7a.hex_28.Def_FoundationsRL_OnlineLearning_ExponentialWeights
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma

open MeasureTheory

namespace EWVIII
open FoundationsRL.OnlineLearning

/-- Hoeffding's lemma for a finitely supported distribution. -/
theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH

theorem one_round {X Y Y' : Type*} (F : Finset (X → Y')) (hF : F.Nonempty) (ℓ : Y' → Y → ℝ)
    (hℓ : ∀ f ∈ F, ∀ x y, ℓ (f x) y ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (hη : 0 < η)
    (x : ℕ → X) (y : ℕ → Y) (t : ℕ) :
    η * ∑ f ∈ F, ewDist ℓ F η x y t f * ℓ (f (x t)) (y t) ≤
      potential ℓ F η x y (t + 1) - potential ℓ F η x y t + η ^ 2 / 8 := by
  set w : (X → Y') → ℝ := fun f => ewWeight ℓ η x y t f with hwdef
  set W := ∑ f ∈ F, w f with hWdef
  have hw : ∀ f, 0 < w f := fun f => Real.exp_pos _
  have hW : 0 < W := Finset.sum_pos (fun f _ => hw f) hF
  have hsucc : ∀ f, ewWeight ℓ η x y (t + 1) f = w f * Real.exp (-η * ℓ (f (x t)) (y t)) := by
    intro f
    simp only [w, ewWeight, cumLoss, Finset.sum_range_succ, ← Real.exp_add]
    ring_nf
  set q : (X → Y') → ℝ := fun f => ewDist ℓ F η x y t f with hqdef
  have hq : ∀ f, q f = w f / W := fun f => rfl
  have hq1 : ∑ f ∈ F, q f = 1 := by
    simp only [hq, ← Finset.sum_div]
    exact div_self hW.ne'
  set m := ∑ f ∈ F, q f * ℓ (f (x t)) (y t) with hmdef
  have hH := hoeff_fin F q (fun f _ => by rw [hq]; exact (div_pos (hw f) hW).le) hq1
    (fun f => m - ℓ (f (x t)) (y t)) (m - 1) m (by linarith)
    (by
      intro f hf
      have := hℓ f hf (x t) (y t)
      constructor <;> linarith [this.1, this.2])
    (by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, m, sub_self])
    η hη
  set S := ∑ f ∈ F, q f * Real.exp (-η * ℓ (f (x t)) (y t)) with hSdef
  have hS : 0 < S := Finset.sum_pos (fun f _ => mul_pos (by rw [hq]; exact div_pos (hw f) hW)
    (Real.exp_pos _)) hF
  have hHS : Real.exp (η * m) * S ≤ Real.exp (η ^ 2 / 8) := by
    have : Real.exp (η * m) * S = ∑ f ∈ F, q f * Real.exp (η * (m - ℓ (f (x t)) (y t))) := by
      rw [hSdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]; ring_nf
    rw [this]; convert hH using 2; ring
  have hlog : η * m + Real.log S ≤ η ^ 2 / 8 := by
    have := Real.log_le_log (by positivity) hHS
    rwa [Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp, Real.log_exp] at this
  have hpot : potential ℓ F η x y (t + 1) - potential ℓ F η x y t = -Real.log S := by
    have h1 : ∑ f ∈ F, ewWeight ℓ η x y (t + 1) f = W * S := by
      simp only [hsucc, hSdef, Finset.mul_sum, hq]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp
    simp only [potential]
    rw [h1, Real.log_mul hW.ne' hS.ne']
    have : ∑ f ∈ F, ewWeight ℓ η x y t f = W := rfl
    rw [this]; ring
  rw [hpot]; linarith

end EWVIII

open FoundationsRL.OnlineLearning in
theorem solution {X Y Y' : Type*} (F : Finset (X → Y')) (hF : F.Nonempty) (ℓ : Y' → Y → ℝ)
    (hℓ : ∀ f ∈ F, ∀ x y, ℓ (f x) y ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (hη : 0 < η)
    (x : ℕ → X) (y : ℕ → Y) (T : ℕ) :
    η * ∑ t ∈ Finset.range T, ∑ f ∈ F, ewDist ℓ F η x y t f * ℓ (f (x t)) (y t) ≤
      potential ℓ F η x y T - potential ℓ F η x y 0 + T * η ^ 2 / 8 := by
  rw [Finset.mul_sum]
  calc ∑ t ∈ Finset.range T, η * ∑ f ∈ F, ewDist ℓ F η x y t f * ℓ (f (x t)) (y t)
      ≤ ∑ t ∈ Finset.range T,
          (potential ℓ F η x y (t + 1) - potential ℓ F η x y t + η ^ 2 / 8) :=
        Finset.sum_le_sum fun t _ => EWVIII.one_round F hF ℓ hℓ η hη x y t
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun t => potential ℓ F η x y t)]
        simp
        ring
