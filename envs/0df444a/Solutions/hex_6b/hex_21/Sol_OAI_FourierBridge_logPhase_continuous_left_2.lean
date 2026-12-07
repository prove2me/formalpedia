-- Prove2me | solution 2 for OAI.FourierBridge.logPhase_continuous_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:40.225109+00:00
-- url     : https://prove2.me/submissions/449b7e55-8cfc-45b2-839a-ca89d9bb37c6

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
