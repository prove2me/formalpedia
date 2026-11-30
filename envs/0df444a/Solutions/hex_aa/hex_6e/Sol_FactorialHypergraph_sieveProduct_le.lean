-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:11:09.146875+00:00
-- url     : https://prove2.me/submissions/210f67e8-20c3-488d-923c-ffe89ec9a838

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_92.hex_b4.Thm_FactorialHypergraph_sieveProduct_le_mul_hFactor
import Theorems.hex_eb.hex_8d.Thm_FactorialHypergraph_sieveProduct_one_le
import Theorems.hex_ed.hex_3d.Thm_FactorialHypergraph_hFactor_nonneg


set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ z : ℝ, 16 ≤ z →
      sieveProduct m z ≤ C * hFactor m / Real.log z := by
  obtain ⟨C, hC0, hC⟩ := sieveProduct_one_le
  refine ⟨C, hC0, ?_⟩
  intro m hm z hz
  have hlogz : (0 : ℝ) < Real.log z := by
    have h1 : Real.log 16 ≤ Real.log z := Real.log_le_log (by norm_num) hz
    have h2 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
    linarith
  calc sieveProduct m z ≤ sieveProduct 1 z * hFactor m := sieveProduct_le_mul_hFactor m hm z
    _ ≤ (C / Real.log z) * hFactor m :=
        mul_le_mul_of_nonneg_right (hC z hz) hFactor_nonneg
    _ = C * hFactor m / Real.log z := by ring
end FactorialHypergraph
