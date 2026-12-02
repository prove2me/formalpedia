-- Prove2me | solution 1 for KKP.witnessV_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:14.858913+00:00
-- url     : https://prove2.me/submissions/69cbca91-7219-493b-9250-46a7e5806cdd

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_1a.hex_09.Thm_KKP_adjacency_witnessV
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    witnessV s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s =
      (s : ℝ) * (114 * (s : ℝ) - 6) := by
  simp only [dotProduct, adjacency_witnessV s hs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, witnessV, Fin.sum_univ_succ, mul_ite, ite_mul,
    sum_zero_coordinate s hs, ite_self, ite_true, ite_false]
  norm_num
  simp +contextual [ite_mul, mul_ite, sum_zero_coordinate s hs]
  ring
end KKP
