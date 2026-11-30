-- Prove2me | solution 1 for NUS.MinimalNUS.sum_eq_zero_of_mem_colLat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:58.917532+00:00
-- url     : https://prove2.me/submissions/8a134b5a-241f-4c80-835a-ea31cd5831ac

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_d8.hex_59.Thm_NUS_MinimalNUS_rho_cast_dot_one
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) {w : Fin n → ℤ} (hw : w ∈ S.colLat P) : ∑ k, w k = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, rfl⟩ := hw
    have h := S.rho_cast_dot_one (R := ℤ) P t
    simpa [dotProduct] using h
  | zero => simp
  | add u v _ _ hu hv => simp [Finset.sum_add_distrib, hu, hv]
  | smul c u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero]
end MinimalNUS
end NUS
