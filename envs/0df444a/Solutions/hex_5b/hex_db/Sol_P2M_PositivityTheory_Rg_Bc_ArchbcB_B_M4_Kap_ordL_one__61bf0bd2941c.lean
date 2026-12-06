-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_one__61bf0bd2941c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:24.417709+00:00
-- url     : https://prove2.me/submissions/b779919a-690e-45d6-ac47-5aee6e6a0305

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
import Theorems.hex_75.hex_46.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_mul__0f98b73679fb
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
theorem _root_.solution : ordL (1 : L) = 0 := by
  have h := ordL_mul' (one_ne_zero : (1 : L) ≠ 0) (one_ne_zero : (1 : L) ≠ 0)
  rw [one_mul] at h
  omega
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
