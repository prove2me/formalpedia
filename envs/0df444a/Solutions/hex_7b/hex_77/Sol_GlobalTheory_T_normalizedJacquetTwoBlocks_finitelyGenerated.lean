-- Prove2me | solution 1 for GlobalTheory.T.normalizedJacquetTwoBlocks_finitelyGenerated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:24.699181+00:00
-- url     : https://prove2.me/submissions/3b95113d-22d1-49a4-98ae-60dcbd521ac9

import Mathlib
import Definitions.hex_ae.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedJacquetTwoBlocksFinitelyGenerated
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_9d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedJacquetTwoBlocksFinitelyGeneratedStatement
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_JacquetFinGen_jacquet_fg
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b n : ℕ) (h : a + b = n) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → π.IsIrreducible → ∃ s : Finset (Jacquet π (unipRad k (two (stdSum h)))), Submodule.span ℂ {w | ∃ g : GL (Fin a) k × GL (Fin b) k, ∃ v ∈ s, w = jac₂ (stdSum h) π g v} = ⊤ := by
  first | exact @GlobalTheory.JacquetFinGen.jacquet_fg | exact GlobalTheory.JacquetFinGen.jacquet_fg | (intros; apply GlobalTheory.JacquetFinGen.jacquet_fg <;> assumption)
end _root_.GlobalTheory.T
