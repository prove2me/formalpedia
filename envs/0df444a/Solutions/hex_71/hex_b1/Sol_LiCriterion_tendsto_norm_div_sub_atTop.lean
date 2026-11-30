-- Prove2me | solution 1 for LiCriterion.tendsto_norm_div_sub_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:02.97802+00:00
-- url     : https://prove2.me/submissions/d8f63aa3-ab26-4c35-bdc2-15efa9790aa6

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.NhdsWithin
import Definitions.hex_db.hex_9e.Def_Lc_LiCriterion_LogDerivPole
import Theorems.hex_d5.hex_9a.Thm_LiCriterion_tendsto_norm_inv_sub

set_option autoImplicit false
open scoped Topology
open Filter
open LiCriterion
namespace LiCriterion
theorem _root_.solution (n : ℂ) (hn : n ≠ 0) (z0 : ℂ) :
    Tendsto (fun z => ‖n / (z - z0)‖) (𝓝[≠] z0) atTop := by
  have hinv : Tendsto (fun z : ℂ => ‖(z - z0)⁻¹‖) (𝓝[≠] z0) atTop := tendsto_norm_inv_sub z0
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hmul : Tendsto (fun z => ‖n‖ * ‖(z - z0)⁻¹‖) (𝓝[≠] z0) atTop :=
    (Filter.Tendsto.pos_mul_atTop hnpos (tendsto_const_nhds) hinv)
  have hrew : (fun z => ‖n / (z - z0)‖) = fun z => ‖n‖ * ‖(z - z0)⁻¹‖ := by
    funext z
    simp [div_eq_mul_inv]
  simpa [hrew, div_eq_mul_inv] using hmul
end LiCriterion
