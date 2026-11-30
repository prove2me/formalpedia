-- Prove2me | solution 1 for Hadamard.OrderOne.hasProdLocallyUniformlyOn_weierstrass_E_one_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:07:21.654032+00:00
-- url     : https://prove2.me/submissions/47bbdf00-f047-4080-b16f-826272599be9

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Theorems.hex_de.hex_f6.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_f3.hex_bf.Thm_Hadamard_weierstrass_E_continuous
import Theorems.hex_94.hex_21.Thm_Hadamard_weierstrass_E_small_disk_norm_sub_one_le
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2)) :
    HasProdLocallyUniformlyOn (fun i (w : ℂ) => weierstrass_E 1 (w / z i))
      (fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i)) (Set.univ : Set ℂ) := by
  classical
  refine hasProdLocallyUniformlyOn_of_forall_compact (β := ℂ)
      (f := fun i (w : ℂ) => weierstrass_E 1 (w / z i))
      (g := fun w : ℂ => ∏' i : ι, weierstrass_E 1 (w / z i))
      isOpen_univ ?_
  intro K hKsub hK
  -- Compact sets are bounded, hence contained in some closed ball.
  obtain ⟨R0, hKR0⟩ := (hK.isBounded.subset_closedBall (0 : ℂ))
  -- Use `R = max R0 1` to ensure `R > 0`.
  let R : ℝ := max R0 1
  have hRpos : 0 < R := by
    have : (0 : ℝ) < 1 := by norm_num
    exact lt_of_lt_of_le this (le_max_right R0 1)
  have hKnorm : ∀ w ∈ K, ‖w‖ ≤ R := by
    intro w hw
    have hw' : w ∈ Metric.closedBall (0 : ℂ) R0 := hKR0 hw
    have hwR0 : ‖w‖ ≤ R0 := by
      have : dist w 0 ≤ R0 := by
        simpa [Metric.mem_closedBall] using hw'
      simpa [dist_eq_norm] using this
    exact le_trans hwR0 (le_max_left R0 1)
  -- Exclude finitely many indices with `‖z i‖ ≤ 2R`.
  let S : Set ι := {i : ι | ‖z i‖ ≤ (2 : ℝ) * R}
  have hSfinite : S.Finite :=
    finite_norm_le_of_summable_inv_norm_sq (z := z) hz0 h (R := (2 : ℝ) * R) (by nlinarith [hRpos])
  have hnotS : ∀ᶠ i in (cofinite : Filter ι), i ∉ S := by
    have : (Sᶜ : Set ι) ∈ (cofinite : Filter ι) := by
      exact Filter.mem_cofinite.2 (by simpa using hSfinite)
    simpa using this
  -- A summable comparison series on `K`.
  let u : ι → ℝ := fun i => (4 * R ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2)
  have hu : Summable u := by
    simpa [u] using h.mul_left (4 * R ^ 2)
  -- Eventual bound by `u` on `K`.
  have hbound :
      ∀ᶠ i in (cofinite : Filter ι), ∀ w ∈ K,
        ‖(weierstrass_E 1 (w / z i) - 1 : ℂ)‖ ≤ u i := by
    filter_upwards [hnotS] with i hi w hwK
    have hwR : ‖w‖ ≤ R := hKnorm w hwK
    have hz_gt : (2 : ℝ) * R < ‖z i‖ := by
      have : ¬‖z i‖ ≤ (2 : ℝ) * R := by simpa [S] using hi
      exact lt_of_not_ge this
    have hz_pos : 0 < ‖z i‖ := norm_pos_iff.2 (hz0 i)
    have hw_le : ‖w‖ ≤ (1 / 2 : ℝ) * ‖z i‖ := by
      have hz_ge : (2 : ℝ) * R ≤ ‖z i‖ := le_of_lt hz_gt
      have hRle : R ≤ (1 / 2 : ℝ) * ‖z i‖ := by linarith [hz_ge]
      exact le_trans hwR hRle
    have hw_div : ‖w‖ / ‖z i‖ ≤ (1 / 2 : ℝ) := (div_le_iff₀ hz_pos).2 hw_le
    have hw_div' : ‖w / z i‖ ≤ (1 / 2 : ℝ) := by simpa [norm_div] using hw_div
    have hE :
        ‖(weierstrass_E 1 (w / z i) - 1 : ℂ)‖ ≤ 4 * ‖w / z i‖ ^ 2 := by
      have hE' := weierstrass_E_small_disk_norm_sub_one_le (h := 1) (z := w / z i) hw_div'
      simpa using hE'
    have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hwR 2
    have hzterm_nonneg : 0 ≤ (1 : ℝ) / ‖z i‖ ^ 2 := by positivity
    have hmul' :
        (4 * ‖w‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) ≤ (4 * R ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
      have hw2' :
          (‖w‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) ≤ (R ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hw2 hzterm_nonneg
      have :=
          mul_le_mul_of_nonneg_left hw2' (by norm_num : 0 ≤ (4 : ℝ))
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hrewrite : 4 * ‖w / z i‖ ^ 2 = (4 * ‖w‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
      simp [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    calc
      ‖(weierstrass_E 1 (w / z i) - 1 : ℂ)‖ ≤ 4 * ‖w / z i‖ ^ 2 := hE
      _ = (4 * ‖w‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := hrewrite
      _ ≤ (4 * R ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := hmul'
      _ = u i := by simp [u]
  have hcts :
      ∀ i, ContinuousOn (fun w : ℂ => (weierstrass_E 1 (w / z i) - 1 : ℂ)) K := by
    intro i
    have hE : Continuous (fun w : ℂ => weierstrass_E 1 (w / z i)) :=
      (weierstrass_E_continuous 1).comp (by fun_prop)
    exact (hE.sub continuous_const).continuousOn
  have hprod :
      HasProdUniformlyOn
        (fun i (w : ℂ) => (1 : ℂ) + (weierstrass_E 1 (w / z i) - 1))
        (fun w : ℂ => ∏' i : ι, ((1 : ℂ) + (weierstrass_E 1 (w / z i) - 1))) K := by
    simpa using
      (Summable.hasProdUniformlyOn_one_add (α := ℂ) (R := ℂ) (K := K) hK hu hbound hcts)
  -- Rewrite `1 + (E - 1) = E`.
  simpa using hprod
end Hadamard.OrderOne
