-- Prove2me | solution 1 for GlobalTheory.T.finite_residueField_of_compact_isAdic_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:52.923067+00:00
-- url     : https://prove2.me/submissions/3fb16566-8324-49b8-8cab-6053f4613883

import Mathlib
import Definitions.hex_c1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteResidueFieldOfCompactIsAdicDvr
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteResidueFieldOfCompactIsAdicDvrStatement
import Theorems.hex_65.hex_0a.Thm_GlobalTheory_ShapeNeg_finite_residueField_of_compact_isAdic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O], IsAdic (IsLocalRing.maximalIdeal O) →
    Finite (IsLocalRing.ResidueField O) := by
  first | exact @GlobalTheory.ShapeNeg.finite_residueField_of_compact_isAdic | exact GlobalTheory.ShapeNeg.finite_residueField_of_compact_isAdic | (intros; apply GlobalTheory.ShapeNeg.finite_residueField_of_compact_isAdic <;> assumption)
end _root_.GlobalTheory.T
