-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LkSegFine2.jm_eq_zero_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:46:24.79656+00:00
-- url     : https://prove2.me/submissions/ea982473-de67-478b-aa26-058ff26ad7a9

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_99.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentTermInjective
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_f8.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutationStatement
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_68.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_FineJacquetSegmentLengthTwo
import Theorems.hex_d0.hex_4b.Thm_GlobalTheory_CompanionTheory_FrobJm_piTensor_rep_isIrreducible
import Theorems.hex_31.hex_6e.Thm_GlobalTheory_CompanionTheory_LkSegFine2_sub_le_ker
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_CompanionTheory_LkSegFine2_two_le_jhMult_of_map
import Theorems.hex_29.hex_fb.Thm_GlobalTheory_CompanionTheory_ProdFL_hasFiniteLength_prodIrr
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegFine2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {h N : ℕ} (x : Fin h → IrrGL k)
    (hd : ∑ a, (x a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hc : IsCosocle π (prodIrr x hd)) (S : Subrepresentation (prodIrr x hd))
    (hu : ∀ S' : Subrepresentation (prodIrr x hd), S'.toRepresentation.IsIrreducible → S' = S) (hS : S ≠ ⊤)
    (φ : (jac (stdBlocks (fun a => (x a).1) hd) S.toRepresentation).Equiv (piTensor fun a => (x a).rep))
    (hJ : jm x hd (prodIrr x hd) = 1) : jm x hd π = 0 := by
  obtain ⟨hi, f, hf, -⟩ := hc
  have hle := sub_le_ker (GlobalTheory.CompanionTheory.ProdFL.hasFiniteLength_prodIrr hA x hd) hi f hf S hu hS
  let ι : S.toRepresentation.IntertwiningMap (prodIrr x hd) := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  by_contra hne
  have h2 := two_le_jhMult_of_map (stdBlocks (fun a => (x a).1) hd) (isSmooth_prodIrr x hd) f hf ι
    Subtype.val_injective (fun z => hle z.2) (GlobalTheory.CompanionTheory.FrobJm.piTensor_rep_isIrreducible hA x)
    (.of_injective φ.symm.toIntertwiningMap φ.symm.toLinearEquiv.injective) (jhMult_ne_zero_iff.1 hne)
  have h3 : (2 : ℕ∞) ≤ 1 := h2.trans_eq hJ
  norm_num at h3
