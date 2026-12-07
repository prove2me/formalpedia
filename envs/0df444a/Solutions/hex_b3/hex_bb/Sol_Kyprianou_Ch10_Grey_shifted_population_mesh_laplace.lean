-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.shifted_population_mesh_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T19:17:39.202205+00:00
-- url     : https://prove2.me/submissions/7c677791-349d-4567-9898-05ca65e60c5c

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_df.hex_ac.Thm_Kyprianou_Ch10_Grey_population_discounted_mesh_transform
import Theorems.hex_57.hex_dc.Thm_Kyprianou_Ch10_Grey_finite_mesh_product_is_discount

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x h δ s : Time) (hδ : 0 < δ) (n : ℕ) :
    let J := fun a : Time => δ + (u h a).toNNReal
    (∫⁻ w, Immigration.expNegExtended ((δ : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x) =
        expNegMass (u s ((J^[n]) δ)).toNNReal (x : Mass) := by
  let J := fun a : Time => δ + (u h a).toNNReal
  let G : ℕ → Time → Ω → Mass := Nat.rec (fun s w => expNegMass δ (Y.process s w))
    (fun _ g s w => expNegMass δ (Y.process s w) * g (s+h) w)
  let v : ℕ → Time := Nat.rec δ (fun _ a => δ + (u h a).toNNReal)
  have hv (k : ℕ) : v k = (J^[k]) δ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change J (v k) = _
      rw [ih,Function.iterate_succ_apply']
  have hProd (k : ℕ) (r : Time) (w : Ω) :
      G k r w = ∏ i ∈ Finset.range (k+1), expNegMass δ (Y.process (r+(i : Time)*h) w) := by
    induction k generalizing r with
    | zero => simp [G]
    | succ k ih =>
      change expNegMass δ (Y.process r w) * G k (r+h) w = _
      rw [ih]
      conv_rhs => rw [Finset.prod_range_succ']
      rw [mul_comm (expNegMass δ (Y.process r w))]
      congr 1
      · apply Finset.prod_congr rfl
        intro i hi
        congr 2
        push_cast
        ring
      · simp
  have H := population_discounted_mesh_transform Y T hB hM u hL x h δ n s univ MeasurableSet.univ
  change (∫⁻ w in univ, G n s w ∂Y.law x) =
      ∫⁻ w in univ, expNegMass (v n) (Y.process s w) ∂Y.law x at H
  rw [Measure.restrict_univ] at H
  simp_rw [hProd,finite_mesh_product_is_discount _ _ hδ] at H
  rw [hv] at H
  exact H.trans (hL x s _)
