-- Prove2me | solution 1 for GlobalTheory.QuadSymbol.NormBaseChange.indexTwo_of_finite_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:23:22.076695+00:00
-- url     : https://prove2.me/submissions/aca3d924-1f6a-4595-bf86-0da9dc0338b5

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSquareMulInfinite
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_b9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsKum
import Definitions.hex_b1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CyclicKummerNormFixedHilbert90
import Definitions.hex_74.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HerbrandPrimeOrder
import Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PIdxUnitsFiniteExtensionAdicCompletion
import Definitions.hex_04.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSubgroupIndexTwo
import Definitions.hex_5c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IndexTwoOfFiniteReal
import Theorems.hex_5d.hex_74.Thm_GlobalTheory_QuadSymbol_NormBaseChange_IndexTwo_of_ringEquiv
import Theorems.hex_09.hex_73.Thm_GlobalTheory_QuadSymbol_NormBaseChange_indexTwo_real
import Theorems.hex_70.hex_c0.Thm_GlobalTheory_QuadSymbol_NormBaseChange_indexTwo_of_isAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZero
open GlobalTheory GlobalTheory.QuadSymbol
open GlobalTheory.QuadSymbol.NormBaseChange
open NormIndex
namespace GlobalTheory.QuadSymbol.NormBaseChange
theorem _root_.solution (B : Type) [Field B] [Algebra ℝ B] [Algebra.IsAlgebraic ℝ B] :
    IndexTwo B := by
  rcases Real.nonempty_algEquiv_or B with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact indexTwo_real.of_ringEquiv e.toRingEquiv
  · exact (indexTwo_of_isAlgClosed ℂ).of_ringEquiv e.toRingEquiv
end GlobalTheory.QuadSymbol.NormBaseChange
