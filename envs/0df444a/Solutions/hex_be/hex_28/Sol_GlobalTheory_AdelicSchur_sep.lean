-- Prove2me | solution 1 for GlobalTheory.AdelicSchur.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:52:24.238149+00:00
-- url     : https://prove2.me/submissions/6dff7b4c-2f86-42b1-b9fb-5e559e3b122e

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlace
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_55.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryOperatorCommutesSchrodinger
import Theorems.hex_70.hex_ac.Thm_GlobalTheory_AdelicSchur_mixed_eq_zero
import Theorems.hex_9a.hex_56.Thm_GlobalTheory_AdelicSchur_fin_exists_ne_one
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_05.hex_c7.Thm_GlobalTheory_HeisSchA_at_mk
import Theorems.hex_f0.hex_7a.Thm_GlobalTheory_HeisSchA_finChar_apply
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_bd.hex_78.Thm_GlobalTheory_PsiNontrivAt_exists_psiAt_ne_one
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.AdelicSchur
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.AdelicSchur
theorem _root_.solution {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (x : κ → AF F)
    (hx : ∀ y : κ → AF F, ψ (x ⬝ᵥ y) = 1) : x = 0 := by
  classical
  have hone : ∀ i (c : AF F), ψ (x i * c) = 1 := fun i c => by
    have := hx (Pi.single i c)
    rwa [dotProduct_single] at this
  funext i
  refine Prod.ext ?_ ?_
  · show (x i).1 = 0
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    rw [map_zero]
    apply mixed_eq_zero
    intro s
    by_contra hT
    set e := InfiniteAdeleRing.ringEquiv_mixedSpace F
    set T := Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (e (x i).1 * s) with hTdef
    have h1 := hone i (GlobalTheory.HeisSchA.mk (e.symm (((2 * T)⁻¹ : ℝ) • s)) 0)
    have hmul : x i * GlobalTheory.HeisSchA.mk (e.symm (((2 * T)⁻¹ : ℝ) • s)) 0 =
        GlobalTheory.HeisSchA.mk ((x i).1 * e.symm (((2 * T)⁻¹ : ℝ) • s)) 0 :=
      Prod.ext rfl (mul_zero _)
    rw [hmul, hψ.2.2 _ (GlobalTheory.HeisSchA.at_mk _)] at h1
    have htr : Algebra.trace ℝ (mixedEmbedding.mixedSpace F)
        (evI F (GlobalTheory.HeisSchA.mk ((x i).1 * e.symm (((2 * T)⁻¹ : ℝ) • s)) 0)) = 1 / 2 := by
      show Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (e ((x i).1 * e.symm (((2 * T)⁻¹ : ℝ) • s))) = 1 / 2
      rw [map_mul, RingEquiv.apply_symm_apply, mul_smul_comm, map_smul, ← hTdef, smul_eq_mul]
      field_simp
    rw [htr] at h1
    have h2 : -(2 * (Real.pi : ℂ) * Complex.I) * (((1 / 2 : ℝ)) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · show (x i).2 = 0
    by_contra hb
    obtain ⟨b, hb'⟩ := fin_exists_ne_one ψ (GlobalTheory.PsiNontrivAt.exists_psiAt_ne_one ψ hψ) hb
    apply hb'
    rw [GlobalTheory.HeisSchA.finChar_apply]
    have := hone i (GlobalTheory.HeisSchA.mk 0 b)
    have hmul : x i * GlobalTheory.HeisSchA.mk 0 b = GlobalTheory.HeisSchA.mk 0 ((x i).2 * b) :=
      Prod.ext (mul_zero _) rfl
    rwa [hmul] at this
end GlobalTheory.AdelicSchur
