-- Prove2me | solution 1 for GlobalTheory.LocalDensityProduct.eq_of_isScalingInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:33:40.185762+00:00
-- url     : https://prove2.me/submissions/54f0f89b-2fea-400c-8a85-e8962d3cdb57

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_1e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableAbsNormInvSq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndexStatement
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscrStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEqStandardAdeleCharRationalDilateStatement
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInvStatement
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ProductLocalDensitiesAdeleCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f8.hex_b1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LocalDualIndex_isScalingInf_of_eq
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_StdAdelicChar_eq_of_psiInf_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
noncomputable section
open GlobalTheory GlobalTheory.LocalDensityProduct
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.LocalDensityProduct
theorem _root_.solution {ψ₀ ψ : AddChar (AF F) ℂ} (h₀ : IsStdChar F ψ₀) (hψ : IsCharAF F ψ)
    {a : F} (ha : a ≠ 0) (hs : IsScalingInf F ψ a) (x : AF F) :
    ψ x = ψ₀ (algebraMap F (AF F) a * x) := by
  have hc : IsCharAF F (ψ₀.mulShift (algebraMap F (AF F) a)) := by
    refine ⟨h₀.1.1.comp (continuous_const_mul _), fun y => h₀.1.2.1 _, fun b => ?_, ?_⟩
    · rw [AddChar.mulShift_apply, ← map_mul]; exact h₀.1.2.2.1 _
    · obtain ⟨y, hy⟩ := h₀.1.2.2.2
      refine ⟨algebraMap F (AF F) a⁻¹ * y, ?_⟩
      rwa [AddChar.mulShift_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  have hs' : IsScalingInf F (ψ₀.mulShift (algebraMap F (AF F) a)) a :=
    isScalingInf_of_eq F h₀ fun _ => rfl
  rw [GlobalTheory.StdAdelicChar.eq_of_psiInf_eq hψ hc fun y => (hs y).trans (hs' y).symm]
  rfl
end GlobalTheory.LocalDensityProduct
