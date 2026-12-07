-- Prove2me | solution 2 for GlobalTheory.MeetsUnit.lreg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:42.375254+00:00
-- url     : https://prove2.me/submissions/e05afb08-7459-40b9-9fef-a3ac18175cc3

import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Definitions.hex_27.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GreenLabelSurjective_Simple
import Definitions.hex_cc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRightInverseCentralProjectorUnitElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.MeetsUnit
variable {G : Type} [Group G] [Fintype G]
theorem solution (g : G) (x : MonoidAlgebra ℂ G) : lreg g x = MonoidAlgebra.single g 1 * x := by 
  rfl
