-- Prove2me | solution 1 for GlobalTheory.LaplaceChar.exists_mul_eq_mul_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:12.527507+00:00
-- url     : https://prove2.me/submissions/b039b3bf-874a-4571-b9ed-e4c71ba9c3cb

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_77.hex_8a.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Branch
import Definitions.hex_a0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeylNumeratorLaplace
import Definitions.hex_98.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjSubMulNegMulOfNormOne
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjDiagonal
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_df.hex_04.Thm_GlobalTheory_DiagonalConjugateExistence_exists_conj_diagonal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LaplaceChar
open ReciprocityTheory.ChartRestriction.TR.Weyl
namespace GlobalTheory.LaplaceChar
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ)
    (ht : Function.Injective t) (hA : A.charpoly = ∏ i, (X - C (t i))) :
    ∃ P : GL (Fin n) ℂ, A * (P : Matrix (Fin n) (Fin n) ℂ) = (P : Matrix (Fin n) (Fin n) ℂ) * diagonal t := by
  first
  | exact @_root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal
  | exact _root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal
  | (apply _root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal <;> assumption)
  | (intros; apply _root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal <;> assumption)
  | (intros; apply @_root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.DiagonalConjugateExistence.exists_conj_diagonal ..)
end GlobalTheory.LaplaceChar
