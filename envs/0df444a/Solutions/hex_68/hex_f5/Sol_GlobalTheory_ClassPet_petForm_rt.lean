-- Prove2me | solution 1 for GlobalTheory.ClassPet.petForm_rt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:44:39.408365+00:00
-- url     : https://prove2.me/submissions/2764e3e9-0206-4bc5-8000-f8ba99130a49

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
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Theorems.hex_95.hex_f2.Thm_GlobalTheory_ClassPet_classSum_rt
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_ClassPet_congSub_le_umax
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_ClassPet_isClassReps_conj
import Theorems.hex_86.hex_68.Thm_GlobalTheory_ClassPet_mem_conj_iff
import Theorems.hex_d9.hex_42.Thm_GlobalTheory_ClassPet_petForm_apply
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_ClassPet_relIndex_conj
import Theorems.hex_ff.hex_47.Thm_GlobalTheory_ClassPet_relIndex_ne_zero_of_cover
import Theorems.hex_c1.hex_e4.Thm_GlobalTheory_ClassPet_rt_mem
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_ClassRefine_classSum_smaller_level
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CoefDuty_Model_exists_isClassReps
import Theorems.hex_5e.hex_b7.Thm_GlobalTheory_CoefDuty_Model_isBounded_umax
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj
import Theorems.hex_30.hex_04.Thm_GlobalTheory_DefiniteClassFinite_exists_finset_double_cosets_Umax
import Theorems.hex_45.hex_c8.Thm_GlobalTheory_T_maxCompactUnitary_conj_relIndex_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end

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
theorem solution (hβ : IsInvForm a β) {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ)
    (hf' : f' ∈ NG.AFall L n a.ρ) (h : GAf L n) :
    petForm a β hβ (NG.rt L n h f) (NG.rt L n h f') = petForm a β hβ f f' := by
  classical
  obtain ⟨p1, i1⟩ := lev_spec hf
  obtain ⟨p2, i2⟩ := lev_spec hf'
  have hN : 0 < lev f * lev f' := Nat.mul_pos p1 p2
  have j1 : InvAt (lev f * lev f') f := i1.mul_right _
  have j2 : InvAt (lev f * lev f') f' := i2.mul_left _
  obtain ⟨⟨N', hN', hc⟩, -, -⟩ := GlobalTheory.CongIndex.finite_index_conj L n (Umax L n) umax_bounded h (lev f * lev f') hN
  obtain ⟨hr1, k1⟩ := rt_mem a hf hN' j1 hc
  obtain ⟨hr2, k2⟩ := rt_mem a hf' hN' j2 hc
  rw [petForm_apply a β hβ hr1 hr2 hN' k1 k2, petForm_apply a β hβ hf hf' hN j1 j2]
  unfold petN
  rw [classSum_rt]
  have hJle : (congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom ≤ congSub L n (lev f * lev f') := by
    intro x hx
    rw [mem_conj_iff] at hx
    have hx' := hc _ hx
    show NG.Cong L n (lev f * lev f') x
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    rwa [e] at hx'
  have hJU := hJle.trans (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have huni := (GlobalTheory.T.maxCompactUnitary_conj_relIndex_eq L n h⁻¹).2
  have hidx := relIndex_conj h (congSub_le_umax N') hJU huni
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hJle (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have hKne := congSub_relIndex_ne_zero (L := L) (n := n) hN'
  have hne : ((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) ≠ 0 := by
    intro h0; apply hKne; rw [← hidx, ← hmul, h0, zero_mul]
  rw [refine_eq a β hβ (congSub_bounded _) hJle hne (reps_spec hN) (isClassReps_conj (reps_spec hN') h) hf hf'
    (fun κ hκ g => by rw [j1 κ hκ g, j2 κ hκ g]), ← hidx, ← hmul, Nat.cast_mul]
  have h1 : (((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 hne
  have h2 : ((congSub L n (lev f * lev f')).relIndex (Umax L n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (congSub_relIndex_ne_zero hN)
  field_simp
