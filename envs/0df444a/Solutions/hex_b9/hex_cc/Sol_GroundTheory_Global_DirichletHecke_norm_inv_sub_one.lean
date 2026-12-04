-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.norm_inv_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:02:58.524193+00:00
-- url     : https://prove2.me/submissions/21021127-9e9c-4f67-bca1-2da5010199f4

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {p : ℕ} [Fact p.Prime]
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution {x : ℚ_[p]} (hx : ‖x‖ = 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  rw [show x⁻¹ - 1 = x⁻¹ * (1 - x) by field_simp, norm_mul, norm_inv, hx, inv_one, one_mul,
    norm_sub_rev]
end GroundTheory.Global.DirichletHecke
