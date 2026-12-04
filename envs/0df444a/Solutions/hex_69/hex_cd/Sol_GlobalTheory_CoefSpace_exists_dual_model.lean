-- Prove2me | solution 1 for GlobalTheory.CoefSpace.exists_dual_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:44:34.186262+00:00
-- url     : https://prove2.me/submissions/d7c56e07-d128-46d3-be43-b3414fe00325

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_8e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHCTypeUConj
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_36.hex_cb.Thm_GlobalTheory_CoefSpace_Conj_isHCTypeU_conj
import Theorems.hex_28.hex_d3.Thm_GlobalTheory_NablaType_exists_isHCTypeU_nablaSq
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_UnitaryHighestWeightUnique_exists_equiv_of_isHCTypeU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Matrix
namespace GlobalTheory.CoefSpace
theorem _root_.solution {n : ℕ} (lam : DomWeight n) (u : Fin n → ℝ)
    (hu : ∀ i, u i = -((lam.w (Fin.rev i) : ℝ) + ((rhoVec n (Fin.rev i) : ℚ) : ℝ)))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (h : IsHCTypeU n u π) :
    ∃ A : H →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ, Function.Injective A ∧ (∀ x, A x ∈ nablaSq ℂ n lam) ∧
      ∀ k : GL (Fin n) ℂ, (k : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ →
        ∀ x, A (π (k : Matrix (Fin n) (Fin n) ℂ) x) = sqAct ℂ n lam (inside₂ ℂ n k) (A x) := by
  obtain ⟨H', _, _, π', e, h1, h2, h3, h4⟩ := GlobalTheory.NablaType.exists_isHCTypeU_nablaSq n lam
  have h5 := Conj.isHCTypeU_conj h1
  rw [← funext hu] at h5
  obtain ⟨A, hA⟩ := GlobalTheory.UnitaryHighestWeightUnique.exists_equiv_of_isHCTypeU n u H H' π _ h h5
  refine ⟨e ∘ₗ A.toLinearMap, h2.comp A.injective, fun x => h3 _, fun k hk x => ?_⟩
  have hk' : (inside₂ ℂ n k : Matrix (Fin n) (Fin n) ℂ) = (k : Matrix (Fin n) (Fin n) ℂ).map star := by
    have : ((k⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (k : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
      Units.inv_eq_of_mul_eq_one_left (Matrix.mem_unitaryGroup_iff'.1 hk)
    show ((k⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ = _
    rw [this]
    rfl
  have hk2 : (inside₂ ℂ n k : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [hk']
    exact Matrix.transpose_mem_unitaryGroup_iff.2 (Unitary.star_mem hk)
  show e (A (π k x)) = sqAct ℂ n lam (inside₂ ℂ n k) (e (A x))
  rw [hA _ hk, ← h4 _ hk2, hk']
end GlobalTheory.CoefSpace
