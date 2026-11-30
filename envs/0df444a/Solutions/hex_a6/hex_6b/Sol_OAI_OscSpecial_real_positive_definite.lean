-- Prove2me | solution 1 for OAI.OscSpecial.real_positive_definite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T05:51:23.088188+00:00
-- url     : https://prove2.me/submissions/c6605f0b-b664-4558-9956-1e344b1a860f

import Definitions.hex_30.hex_d3.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianFiberMass
import Definitions.hex_5b.hex_e3.Def_OAI_NumberTheory_DirichletL_Poisson_GaussianMoments
import Theorems.hex_84.hex_fa.Thm_OAI_OscSpecial_coefficient_re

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
open Filter Real Asymptotics
open ActualEisensteinCubic
open OAI.OscSpecial
namespace OAI.OscSpecial
theorem _root_.solution {η a b : ℝ} (hη : 0 < η) (hq : q a b ≠ 0) :
    0 < (A η a b).re * (D η a b).re - (B η a b).re ^ 2 := by
  obtain ⟨hA, hB, hD⟩ := coefficient_re η a b hq
  rw [hA, hB, hD]
  nlinarith [sq_pos_of_pos hη]
end OAI.OscSpecial
