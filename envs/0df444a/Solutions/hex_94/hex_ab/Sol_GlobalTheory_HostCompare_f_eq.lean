-- Prove2me | solution 1 for GlobalTheory.HostCompare.f_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:10.328237+00:00
-- url     : https://prove2.me/submissions/ce627669-b9de-4439-ad1e-d6557f0dc800

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_d0.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_HostConjugateIdeal
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SplitOfFactorisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GlobalTheory GlobalTheory.HostCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.HostCompare
theorem _root_.solution (H : IndefiniteRowSideFullHecke.HostConjugateIdeal.Host E) : H.f = Module.finrank ℚ E / 2 := by
  rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E,
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E, Nat.mul_div_cancel _ two_pos]
  rfl
end GlobalTheory.HostCompare
