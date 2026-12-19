-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LkSegFine2.jm_term_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:41:33.839758+00:00
-- url     : https://prove2.me/submissions/3ac0bacc-966b-48a2-9df3-3f4350b6f775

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
import Theorems.hex_02.hex_a5.Thm_GlobalTheory_CompanionTheory_LkSegFine2_not_isSubquotient_dec
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_CompanionTheory_LkSegFine2_exists_sub
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_CompanionTheory_LkSegFine2_jm_perm_prod
import Theorems.hex_7b.hex_69.Thm_GlobalTheory_CompanionTheory_LkSegFine2_jm_eq_zero_of_sub
import Theorems.hex_04.hex_9a.Thm_GlobalTheory_CompanionTheory_LkSegFine2_sub_ne_top
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff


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
namespace GlobalTheory.CompanionTheory.LkSegFine2
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hZ : GlobalTheory.Published.SegmentRepresentation) (ρ : IrrGL k)
    (hρ : ρ.IsCusp) {N : ℕ} (hd : ∑ a, ((seg2 ρ hρ).term a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (hc : IsCosocle π (prodIrr (seg2 ρ hρ).term hd)) :
    jm (seg2 ρ hρ).term hd π = 0 := by
  obtain ⟨S, -, hu, ⟨φ⟩⟩ := exists_sub hZ (seg2 ρ hρ) hd
  have hy : ∑ a, (dec (seg2 ρ hρ) a).1 = N := hd
  have h1 : jm (dec (seg2 ρ hρ)) hy (prodIrr (seg2 ρ hρ).term hd) = 1 :=
    jm_perm_prod hA (seg2 ρ hρ) Fin.revPerm hy hd
  have h2 : jhMult (piTensor fun a => (dec (seg2 ρ hρ) a).rep)
      (jac (stdBlocks (fun a => ((seg2 ρ hρ).term a).1) hd) (prodIrr (seg2 ρ hρ).term hd)) ≠ 0 := by
    refine ne_of_eq_of_ne h1 one_ne_zero
  exact jm_eq_zero_of_sub hA _ hd π hc S hu
    (sub_ne_top _ S φ (jhMult_ne_zero_iff.1 h2) (not_isSubquotient_dec hA ρ hρ)) φ
    (jm_perm_prod hA (seg2 ρ hρ) 1 hd hd)
end GlobalTheory.CompanionTheory.LkSegFine2
