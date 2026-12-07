-- Prove2me | solution 1 for GlobalTheory.UnfoldQ.isLevi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:10.491328+00:00
-- url     : https://prove2.me/submissions/0543152d-e8e9-4c7e-b181-8ac76549f7e1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_39.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountableStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjectiveStatement
import Definitions.hex_cf.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLiftStatement
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapContinuousStatement
import Definitions.hex_8b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMemStatement
import Definitions.hex_c1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExistsStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentMeasureFormulaStatement
import Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfolding
import Theorems.hex_7d.hex_b4.Thm_P2M_GlobalTheory_UnfoldQ_mat_mul__0f9d661a08b4
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_0f.hex_6c.Thm_P2M_GlobalTheory_IterBochner_mat_mul__344a6a03f821
import Theorems.hex_13.hex_6b.Thm_P2M_GlobalTheory_LeviDecomp_mat_mul__5a71f2af4bd4
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnfoldQ
namespace GlobalTheory.UnfoldQ
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} (H : Plane E d d₁) {t t' : (AE F E)ˣ} {h₁ h₁' : UA σ W₁.J}
    {h h' : UA σ W.J} (e : IsLevi H t h₁ h) (e' : IsLevi H t' h₁' h') : IsLevi H (t * t') (h₁ * h₁') (h * h') := by
  obtain ⟨ex, ey, eι⟩ := e
  obtain ⟨ex', ey', eι'⟩ := e'
  refine ⟨?_, ?_, ?_⟩
  · rw [mat_mul', ← Matrix.mulVec_mulVec, ex', Matrix.mulVec_smul, ex, smul_smul, Units.val_mul, mul_comm]
  · rw [mat_mul', ← Matrix.mulVec_mulVec, ey', Matrix.mulVec_smul, ey, smul_smul, mul_inv_rev, Units.val_mul, map_mul]
  · rw [mat_mul', mat_mul', Matrix.mul_assoc, eι', ← Matrix.mul_assoc, eι, Matrix.mul_assoc]
end GlobalTheory.UnfoldQ
