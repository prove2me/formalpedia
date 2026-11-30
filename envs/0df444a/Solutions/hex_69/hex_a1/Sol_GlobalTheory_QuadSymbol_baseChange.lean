-- Prove2me | solution 1 for GlobalTheory.QuadSymbol.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T07:17:11.753568+00:00
-- url     : https://prove2.me/submissions/f4565427-1277-4bde-b2e8-ebc27784fef5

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
import Theorems.hex_53.hex_1e.Thm_GlobalTheory_QuadSymbol_NormBaseChange_indexTwo_infinite
import Theorems.hex_12.hex_21.Thm_GlobalTheory_QuadSymbol_NormBaseChange_indexTwo_finite
import Theorems.hex_1a.hex_4b.Thm_GlobalTheory_QuadSymbol_NormBaseChange_baseChangeAt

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
open NormBaseChange
namespace GlobalTheory.QuadSymbol
theorem _root_.solution : ∀ (F E K L : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra F E] [Algebra F K] [Algebra K L]
    [Algebra E L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F E L]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsQuadraticExtension K L],
    Algebra.adjoin K (Set.range (algebraMap E L)) = ⊤ →
    (∀ v : HeightOneSpectrum (𝓞 F), BaseChangeAt F E K L (v.adicCompletion F)) ∧
    ∀ v : InfinitePlace F, BaseChangeAt F E K L v.Completion := by
  intro F E K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgen
  have hE := Algebra.IsQuadraticExtension.finrank_eq_two F E
  have hL := Algebra.IsQuadraticExtension.finrank_eq_two K L
  exact ⟨fun v => baseChangeAt F E K L _ hE hL hgen (indexTwo_finite F v),
    fun w => baseChangeAt F E K L _ hE hL hgen (indexTwo_infinite F w)⟩
end GlobalTheory.QuadSymbol
