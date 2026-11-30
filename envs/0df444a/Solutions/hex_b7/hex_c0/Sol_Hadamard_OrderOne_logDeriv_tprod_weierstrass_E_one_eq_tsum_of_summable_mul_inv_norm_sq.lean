-- Prove2me | solution 1 for Hadamard.OrderOne.logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_mul_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:28.284213+00:00
-- url     : https://prove2.me/submissions/0d468df1-7105-4e8d-9665-fa2ba8a896a1

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Definitions.hex_7f.hex_c5.Def_Hadamard_OrderOne_LogDerivMultiplicity
import Theorems.hex_9c.hex_8b.Thm_Hadamard_OrderOne_logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
import Theorems.hex_5e.hex_d3.Thm_Hadamard_OrderOne_logDeriv_weierstrass_E_one_div
import Theorems.hex_11.hex_c1.Thm_Hadamard_OrderOne_summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Filter
open scoped BigOperators
namespace Hadamard
namespace OrderOne
private lemma summable_inv_norm_sq_withMultiplicity_of_summable_mul_inv_norm_sq
    {ι : Type} {z : ι → ℂ} {m : ι → ℕ}
    (h : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ 2))
    : Summable (fun j : WithMultiplicity ι m => (1 : ℝ) / ‖z j.1‖ ^ 2) := by
  classical
  have hnonneg :
      ∀ j : WithMultiplicity ι m, 0 ≤ (1 : ℝ) / ‖z j.1‖ ^ 2 := by
    intro j
    positivity
  refine
    (summable_sigma_of_nonneg
      (f := fun j : WithMultiplicity ι m => (1 : ℝ) / ‖z j.1‖ ^ 2) hnonneg).2 ?_
  refine ⟨?_, ?_⟩
  · intro i
    exact (hasSum_fintype (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ 2)).summable
  · have hrewrite :
        (fun i : ι => ∑' _ : Fin (m i), (1 : ℝ) / ‖z i‖ ^ 2) =
          (fun i : ι => (m i : ℝ) / ‖z i‖ ^ 2) := by
      funext i
      calc
        (∑' _ : Fin (m i), (1 : ℝ) / ‖z i‖ ^ 2) =
            (m i : ℝ) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
              simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = (m i : ℝ) / ‖z i‖ ^ 2 := by simp [div_eq_mul_inv]
    simpa [hrewrite, div_eq_mul_inv] using h
set_option maxHeartbeats 800000 in
-- The `tsum_sigma'` reindexing is the remaining heartbeat hotspot.
private lemma tsum_withMultiplicity_eq_tsum_sigma
    {ι : Type} {z : ι → ℂ} {m : ι → ℕ} {x : ℂ}
    (hsumR : Summable (fun j : WithMultiplicity ι m => x / (z j.1 * (x - z j.1)))) :
    (∑' j : WithMultiplicity ι m, x / (z j.1 * (x - z j.1))) =
      ∑' i : ι, ∑' _ : Fin (m i), x / (z i * (x - z i)) := by
  simpa [WithMultiplicity] using
    (hsumR.tsum_sigma'
      (fun i =>
        (hasSum_fintype (fun _ : Fin (m i) => x / (z i * (x - z i)))).summable))
private lemma tsum_fintype_eq_mul_tsum_term
    {ι : Type} {z : ι → ℂ} {m : ι → ℕ} {x : ℂ} :
    (fun i : ι => (∑' _ : Fin (m i), x / (z i * (x - z i)))) =
      (fun i : ι => (m i : ℂ) * (x / (z i * (x - z i)))) := by
  funext i
  simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
end OrderOne
end Hadamard
end

set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type} {z : ι → ℂ} {m : ι → ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    logDeriv
        (fun w : ℂ => ∏' j : WithMultiplicity ι m, weierstrass_E 1 (w / z j.1)) x =
      ∑' i : ι, (m i : ℂ) * (x / (z i * (x - z i))) := by
  classical
  have hz0' : ∀ j : WithMultiplicity ι m, z j.1 ≠ 0 := by
    intro j
    exact hz0 j.1
  have h' : Summable (fun j : WithMultiplicity ι m => (1 : ℝ) / ‖z j.1‖ ^ 2) :=
    summable_inv_norm_sq_withMultiplicity_of_summable_mul_inv_norm_sq (z := z) (m := m) h
  have hx' : ∀ j : WithMultiplicity ι m, x ≠ z j.1 := by
    intro j
    exact hx j.1
  have hlog :
      logDeriv (fun w : ℂ => ∏' j : WithMultiplicity ι m, weierstrass_E 1 (w / z j.1)) x =
        ∑' j : WithMultiplicity ι m, x / (z j.1 * (x - z j.1)) :=
    logDeriv_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
      (z := fun j : WithMultiplicity ι m => z j.1) hz0' h' x hx'
  have hsumR : Summable (fun j : WithMultiplicity ι m => x / (z j.1 * (x - z j.1))) := by
    have hsum_log :
        Summable (fun j : WithMultiplicity ι m =>
          logDeriv (fun w : ℂ => weierstrass_E 1 (w / z j.1)) x) := by
      simpa using
        summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
          (z := fun j : WithMultiplicity ι m => z j.1) hz0' h' x hx'
    have hterm :
        (fun j : WithMultiplicity ι m =>
            logDeriv (fun w : ℂ => weierstrass_E 1 (w / z j.1)) x) =
          (fun j : WithMultiplicity ι m => x / (z j.1 * (x - z j.1))) := by
      funext j
      simpa using logDeriv_weierstrass_E_one_div (a := z j.1) (x := x) (hz0 j.1) (hx j.1)
    simpa [hterm] using hsum_log
  have hSigma :=
    tsum_withMultiplicity_eq_tsum_sigma (z := z) (m := m) (x := x) hsumR
  have hInner := tsum_fintype_eq_mul_tsum_term (z := z) (m := m) (x := x)
  calc
    logDeriv (fun w : ℂ => ∏' j : WithMultiplicity ι m, weierstrass_E 1 (w / z j.1)) x
        = ∑' j : WithMultiplicity ι m, x / (z j.1 * (x - z j.1)) := hlog
    _ = ∑' i : ι, ∑' _ : Fin (m i), x / (z i * (x - z i)) := hSigma
    _ = ∑' i : ι, (m i : ℂ) * (x / (z i * (x - z i))) := by
          simp only [hInner]
end Hadamard.OrderOne
