-- Prove2me | solution 1 for GlobalTheory.InertTwoFac.inv_mem_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:42.820359+00:00
-- url     : https://prove2.me/submissions/f150b7c3-2702-44f1-85b3-3d1cafd1202f

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_eb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizerStatement
import Definitions.hex_87.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTwoSmulMemAdelicLatticeAtFinitePlaceStatement
import Definitions.hex_29.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformMemUnitaryLatticeStabilizerStatement
import Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceStabilizerTwoFactorDecomposition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertTwoFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertTwoFac
theorem _root_.solution {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F} {h : UA σ W.J}
    (hh : h ∈ GlobalTheory.InertSph.KAt σ W v) : h⁻¹ ∈ GlobalTheory.InertSph.KAt σ W v := by
  have e1 : mat h⁻¹ * mat h = 1 := by
    show mat (h⁻¹ * h) = 1
    rw [inv_mul_cancel]; rfl
  refine ⟨fun u hu => ?_, fun z hz => ?_⟩
  · have h2 : u • (mat h - 1) = 0 := hh.1 u hu
    have : mat h⁻¹ - 1 = -(mat h⁻¹ * (mat h - 1)) := by rw [Matrix.mul_sub, e1]; noncomm_ring
    rw [this, smul_neg, ← Matrix.mul_smul, h2, Matrix.mul_zero, neg_zero]
  · rw [inv_inv]; exact ⟨(hh.2 z hz).2, (hh.2 z hz).1⟩
end GlobalTheory.InertTwoFac
