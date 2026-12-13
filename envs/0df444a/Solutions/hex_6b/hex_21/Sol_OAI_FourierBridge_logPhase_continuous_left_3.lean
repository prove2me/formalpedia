-- Prove2me | solution 3 for OAI.FourierBridge.logPhase_continuous_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:58.227739+00:00
-- url     : https://prove2.me/submissions/52b1f97f-8ee3-4e24-9591-932f51d51da8

import Mathlib
import Definitions.hex_16.hex_23.Def_OAI_NumberTheory_DirichletL_Cusp_MatrixPhases
import Definitions.hex_7c.hex_70.Def_OAI_NumberTheory_DirichletL_GaussSum_SexticNormalization
import Definitions.hex_21.hex_a5.Def_OAI_NumberTheory_DirichletL_GaussSum_LocalProductAssembly
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.FourierBridge
open scoped FourierTransform SchwartzMap
theorem solution (y : ℝ) :
    Continuous (fun t : ℝ => logPhase t y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold logPhase; first | fun_prop | continuity | measurability | simp_all | aesop)
