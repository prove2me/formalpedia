-- Prove2me | solution 1 for SquareMaximality.Boundary.log_component_product_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:46.695716+00:00
-- url     : https://prove2.me/submissions/3fa6ce73-a26b-43dd-820f-929560fafe13

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    {m a b c : ℕ} {f : Fin m → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : ∀ i, 0 < f i)
    (hprod : (a : ℝ) / (b : ℝ) ≤
      ((c : ℝ) / (b : ℝ)) * ∏ i, ((f i : ℝ) / (b : ℝ))) :
    Real.log (a : ℝ) - Real.log (b : ℝ) ≤
      (Real.log (c : ℝ) - Real.log (b : ℝ)) +
        ∑ i, (Real.log (f i : ℝ) - Real.log (b : ℝ)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hfR : ∀ i, (0 : ℝ) < f i := fun i => by exact_mod_cast hf i
  have hleft : 0 < (a : ℝ) / (b : ℝ) := div_pos haR hbR
  have hfactor : 0 < (c : ℝ) / (b : ℝ) := div_pos hcR hbR
  have hfamily : 0 < ∏ i, ((f i : ℝ) / (b : ℝ)) := by
    exact Finset.prod_pos fun i _ => div_pos (hfR i) hbR
  have hright : 0 < ((c : ℝ) / (b : ℝ)) *
      ∏ i, ((f i : ℝ) / (b : ℝ)) := mul_pos hfactor hfamily
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (a : ℝ) / (b : ℝ) ∈ Set.Ioi 0 from hleft)
    (show ((c : ℝ) / (b : ℝ)) * ∏ i, ((f i : ℝ) / (b : ℝ)) ∈ Set.Ioi 0
      from hright) hprod
  rw [Real.log_div (ne_of_gt haR) (ne_of_gt hbR),
    Real.log_mul (ne_of_gt hfactor) (ne_of_gt hfamily),
    Real.log_div (ne_of_gt hcR) (ne_of_gt hbR),
    Real.log_prod] at hlog
  · simpa only [Finset.sum_const_zero, Finset.sum_sub_distrib,
      Real.log_div (ne_of_gt (hfR _)) (ne_of_gt hbR)] using hlog
  · intro i _
    exact ne_of_gt (div_pos (hfR i) hbR)
end SquareMaximality.Boundary
