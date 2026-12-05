-- Prove2me | solution 1 for GlobalTheory.JetBlock.subOne_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:03.843061+00:00
-- url     : https://prove2.me/submissions/a403e81f-172a-4de2-8dd6-774664b30eec

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_59.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormLeOfCoord
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalRowWeight
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSubstLe
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Theorems.hex_94.hex_5a.Thm_Formalism_GradedWeylDivisibility_dualWeylMul
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_6b.hex_a9.Thm_GlobalTheory_JetBlock_fockF_rename
import Theorems.hex_9a.hex_ef.Thm_GlobalTheory_JetBlock_fock_mul_det
import Theorems.hex_7b.hex_91.Thm_GlobalTheory_JetBlock_fock_subst_le
import Theorems.hex_7e.hex_aa.Thm_GlobalTheory_JetBlock_incl_injective
import Theorems.hex_f6.hex_5a.Thm_GlobalTheory_JetBlock_natW_eq_rowNu
import Theorems.hex_d0.hex_50.Thm_GlobalTheory_JetBlock_rename_hw
import Theorems.hex_73.hex_77.Thm_GlobalTheory_JetBlock_toNat_eq
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_LvT_PtNorm_eN_eq
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_LvT_PtNorm_eN_pos
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_LvT_PtNorm_fockF_eq
import Theorems.hex_f0.hex_b1.Thm_GlobalTheory_SubstMem_det_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Formalism.REAL (fockF)
open GlobalTheory.SubstMem (padRows)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (substAdj sharp ptTable)
open GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open GlobalTheory.LvT.PtNorm (eN eN_pos eN_eq fockF_eq fockL_nonneg gram gram_dot gram_psd gram_sub_psd psd_prod)
open GlobalTheory.JetPoint (expL expR)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetBlock
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem solution (hab : a ≤ b) {lam ν : DomWeight a} {lam' : DomWeight b} {s' s : ℤ}
    (h : IsStepWeight lam ν lam' s' s) (hg : a < b ∨ lastEntry ν = 0) (A : Matrix (Fin a) (Fin b) ℂ)
    {f : MvPolynomial (Fin a × Fin a) ℂ} (hf : f ∈ nablaSq ℂ a lam) :
    (fockL (subOne hab A (lastEntry ν) f) (subOne hab A (lastEntry ν) f)).re ≤
      ((∏ i, sing hab A i ^ (ν.w i).toNat) ^ 2 * (eN lam' / eN lam)) * (fockL f f).re := by
  obtain ⟨h0, -, h1⟩ := (fock_subst_le hab A).choose_spec
  have h2 := h1 (fun i => lam.natW i + lastEntry ν) (f * GlobalTheory.WeylMinorDual.gdet ℂ a ^ lastEntry ν)
    ((dualWeylMul ℂ a a _ _ _ _).1 hf (GlobalTheory.SubstMem.det_pow_mem a _))
  have h3 := fock_mul_det lam.natW (natW_antitone lam) (lastEntry ν) hf
  have h4 : fockF (hw ℂ (le_refl a) fun i => lam.natW i + lastEntry ν)
      (hw ℂ (le_refl a) fun i => lam.natW i + lastEntry ν) = eN lam' := by
    rw [← eN_eq, Formalism.BasicNotions.extremal, natW_eq_rowNu hab h hg, ← rename_hw hab, fockF_rename (incl_injective hab)]
  have h5 : fockF (hw ℂ (le_refl a) lam.natW) (hw ℂ (le_refl a) lam.natW) = eN lam := eN_eq lam
  rw [h4, h5] at h3
  have h6 := congrArg Complex.re h3
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, div_eq_iff (eN_pos lam').ne'] at h6
  rw [h6, fockF_eq, fockF_eq] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [toNat_eq h, ← Finset.prod_pow, ← pow_mul, mul_comm 2, sing]
  ring
