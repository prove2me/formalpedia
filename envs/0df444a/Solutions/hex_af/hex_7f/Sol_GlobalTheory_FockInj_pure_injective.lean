-- Prove2me | solution 1 for GlobalTheory.FockInj.pure_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:35.856127+00:00
-- url     : https://prove2.me/submissions/9a928c13-3e65-43e5-9e7d-441351ed7e20

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Theorems.hex_51.hex_96.Thm_GlobalTheory_FockInj_pure_C
import Theorems.hex_b4.hex_5d.Thm_GlobalTheory_FockInj_pure_mem
import Theorems.hex_5a.hex_eb.Thm_GlobalTheory_FockInj_pure_X_mul
import Theorems.hex_1d.hex_27.Thm_GlobalTheory_FockInj_injective_of_pderiv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockInj
variable {ι X : Type} {A B : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
namespace GlobalTheory.FockInj
theorem _root_.solution (hadd : ∀ f f', P f → P f' → P (f + f')) (hsm : ∀ (a : ℂ) f, P f → P (a • f))
    (hA : ∀ i f, P f → P (A i f)) (hc : ∀ i j f, P f → A i (A j f) = A j (A i f))
    (Aadd : ∀ i f f', P f → P f' → A i (f + f') = A i f + A i f')
    (Asm : ∀ i (a : ℂ) f, P f → A i (a • f) = a • A i f)
    (Badd : ∀ i f f', P f → P f' → B i (f + f') = B i f + B i f')
    (Bsm : ∀ i (a : ℂ) f, P f → B i (a • f) = a • B i f)
    (c : ι → ℂ) (hc0 : ∀ i, c i ≠ 0)
    (hBA : ∀ i j f, P f → B i (A j f) = A j (B i f) + (if i = j then c i else 0) • f)
    {f : X → ℂ} (hf : P f) (hf0 : f ≠ 0) (hB : ∀ i, B i f = 0) : Function.Injective (pureTensorL A f) := by
  have hm := pure_mem hadd hsm hA hf
  have hX := pure_X_mul hadd hsm hA hc Aadd Asm hf
  have key : ∀ i Q, B i (pureTensorL A f Q) = c i • pureTensorL A f (MvPolynomial.pderiv i Q) := by
    intro i Q
    induction Q using MvPolynomial.induction_on with
    | C a => rw [pure_C, Bsm _ _ _ hf, hB, MvPolynomial.pderiv_C, map_zero, smul_zero, smul_zero]
    | add p q hp hq => rw [map_add, Badd _ _ _ (hm _) (hm _), hp, hq, map_add, map_add, smul_add]
    | mul_X p j hp =>
      rw [mul_comm, hX, hBA _ _ _ (hm _), hp, Asm _ _ _ (hm _), ← hX, MvPolynomial.pderiv_mul, map_add, smul_add,
        add_comm]
      congr 1
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, MvPolynomial.pderiv_X_self, one_mul]
      · rw [if_neg h, MvPolynomial.pderiv_X_of_ne (Ne.symm h), zero_mul, map_zero, zero_smul, smul_zero]
  refine injective_of_pderiv _ (fun Q hQ i => ?_) fun a ha => ?_
  · have h := key i Q
    have h2 := Bsm i 0 f hf
    rw [zero_smul, zero_smul] at h2
    rw [hQ, h2] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (hc0 i)
  · rw [pure_C] at ha
    exact (smul_eq_zero.1 ha).resolve_right hf0
end GlobalTheory.FockInj
