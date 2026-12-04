-- Prove2me | solution 1 for GlobalTheory.ClassPet.classSum_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:54:10.762613+00:00
-- url     : https://prove2.me/submissions/bced051a-720a-4fa2-8c6b-42ee670c5513

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexConj
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEqStatement
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Theorems.hex_86.hex_68.Thm_GlobalTheory_ClassPet_mem_conj_iff
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
open Classical
namespace GlobalTheory.ClassPet
theorem _root_.solution {K : Subgroup (GAf L n)} (T : Finset (GAf L n)) (h : GAf L n) (f f' : GAf L n → a.W) :
    classSum a β K T (NG.rt L n h f) (NG.rt L n h f') =
      classSum a β (K.map (MulAut.conj h⁻¹).toMonoidHom) (T.image (· * h)) f f' := by
  classical
  unfold classSum
  rw [Finset.sum_image (fun x _ y _ e => mul_right_cancel e)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : Nat.card {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ K} =
      Nat.card {γ : GQ L n // (t * h)⁻¹ * (γ : GAf L n) * (t * h) ∈ K.map (MulAut.conj h⁻¹).toMonoidHom} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
    rw [mem_conj_iff]
    constructor <;> intro hh <;> convert hh using 1 <;> group
  rw [hc]
  rfl
end GlobalTheory.ClassPet
