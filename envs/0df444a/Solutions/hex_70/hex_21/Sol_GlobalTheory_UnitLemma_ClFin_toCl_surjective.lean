-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ClFin.toCl_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:57:27.095178+00:00
-- url     : https://prove2.me/submissions/7252a312-15d4-473e-a2f2-55d166b93cb8

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadraticStatement
import Definitions.hex_e6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFieldsStatement
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebraStatement
import Definitions.hex_2d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ClFin
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.ClFin
theorem _root_.solution : Function.Surjective (toCl B) := by
  intro k
  induction k using Quot.ind with
  | mk x => exact ⟨QuotientGroup.mk ⟨x.1, x.2⟩, rfl⟩
end GlobalTheory.UnitLemma.ClFin
