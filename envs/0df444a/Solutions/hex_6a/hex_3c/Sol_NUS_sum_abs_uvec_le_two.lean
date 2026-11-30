-- Prove2me | solution 1 for NUS.sum_abs_uvec_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:09.078335+00:00
-- url     : https://prove2.me/submissions/7fc4f0be-b0c9-4ca0-831a-0d7e41983377

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {n : ℕ} (t : Sym2 (Fin n)) :
    ∑ i, |uvec t i| ≤ 2 := by
  classical
  induction t using Sym2.ind with
  | _ a b =>
    rw [uvec_mk]
    have ha : (∑ i, |(Pi.single a 1 : Fin n → ℤ) i|) = 1 := by
      simp only [Pi.single_apply, abs_ite, abs_one, abs_zero]
      have h := Finset.sum_ite_eq' (Finset.univ : Finset (Fin n)) a
        (fun _ => (1 : ℤ))
      simpa only [Finset.mem_univ, if_true] using h
    have hb : (∑ i, |(Pi.single b 1 : Fin n → ℤ) i|) = 1 := by
      simp only [Pi.single_apply, abs_ite, abs_one, abs_zero]
      have h := Finset.sum_ite_eq' (Finset.univ : Finset (Fin n)) b
        (fun _ => (1 : ℤ))
      simpa only [Finset.mem_univ, if_true] using h
    calc
      ∑ i, |((Pi.single a 1 : Fin n → ℤ) + (Pi.single b 1 : Fin n → ℤ)) i| ≤
          ∑ i, (|(Pi.single a 1 : Fin n → ℤ) i| +
            |(Pi.single b 1 : Fin n → ℤ) i|) :=
        Finset.sum_le_sum fun i _ => abs_add_le _ _
      _ = (∑ i, |(Pi.single a 1 : Fin n → ℤ) i|) +
          ∑ i, |(Pi.single b 1 : Fin n → ℤ) i| := Finset.sum_add_distrib
      _ = 2 := by rw [ha, hb]; norm_num
end NUS
