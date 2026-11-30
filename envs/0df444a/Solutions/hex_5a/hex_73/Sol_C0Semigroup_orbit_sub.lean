-- Prove2me | solution 1 for C0Semigroup.orbit_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:36.713381+00:00
-- url     : https://prove2.me/submissions/cf842de9-d7b8-45fa-96b3-931617a95c66

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup

set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)
namespace C0Semigroup
theorem _root_.solution (y : X) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    S.T (a + h) y - S.T a y = S.T a (S.T h y - y) := by
  rw [S.T_add a h ha hh, ContinuousLinearMap.comp_apply, map_sub]
end C0Semigroup
