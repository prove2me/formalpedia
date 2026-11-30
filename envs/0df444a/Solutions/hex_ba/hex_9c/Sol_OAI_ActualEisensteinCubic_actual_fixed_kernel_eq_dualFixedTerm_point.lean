-- Prove2me | solution 1 for OAI.ActualEisensteinCubic.actual_fixed_kernel_eq_dualFixedTerm_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T06:45:33.864005+00:00
-- url     : https://prove2.me/submissions/3f937dcb-aef7-4921-a918-f77bcc4eaa3b

import Definitions.hex_f0.hex_6e.Def_OAI_NumberTheory_DirichletL_GaussSum_AbelPhaseLimit
import Definitions.hex_10.hex_00.Def_OAI_NumberTheory_DirichletL_GaussSum_ThetaLocalRows
import Theorems.hex_c6.hex_53.Thm_OAI_ActualEisensteinCubic_actual_fixed_kernel_eq_dualFixedTerm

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
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open OAI.ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT Complex
open EisensteinEmbedding ConcreteTraceCRT Complex
open scoped Topology
open Filter
namespace OAI.ActualEisensteinCubic
theorem _root_.solution
    (a b : ℤ) (η : ℝ) (z : ℤ × ℤ) :
    actualFixedDualKernel a b η (dualFrequencyEquiv z) =
      OscSpecial.dualFixedTerm η (a : ℝ) (b : ℝ) z := by
  rcases z with ⟨k,l⟩
  exact actual_fixed_kernel_eq_dualFixedTerm a b k l η
end OAI.ActualEisensteinCubic
