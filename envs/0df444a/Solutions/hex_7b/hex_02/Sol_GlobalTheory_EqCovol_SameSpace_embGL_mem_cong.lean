-- Prove2me | solution 1 for GlobalTheory.EqCovol.SameSpace.embGL_mem_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:42.571998+00:00
-- url     : https://prove2.me/submissions/4aa14005-6be7-4a0e-ad48-d7a02163c519

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_e4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIsometryFlagDomainGroupNeZero
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexComapPairOfDenseImage
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSelfDualTraceFormStatement
import Definitions.hex_fd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcmStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceDetEqOneOfThreeLeStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainDataOfFiniteIndexSubgroupStatement
import Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEqStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpace
import Theorems.hex_32.hex_d9.Thm_GlobalTheory_EqCovol_SameSpace_mem_cong
import Theorems.hex_34.hex_d4.Thm_GlobalTheory_EqCovol_SameSpace_embGL_val
import Theorems.hex_41.hex_41.Thm_GlobalTheory_EqCovol_SameSpace_emb_injective
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_EqCovol_SameSpace_isU_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d4.hex_ea.Thm_GlobalTheory_AdLat_Model_fv_mem_hat
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_dd.hex_b4.Thm_GlobalTheory_CubeLift_mem_cong
import Theorems.hex_31.hex_5f.Thm_GlobalTheory_FiniteCovolume_embGL_val
import Theorems.hex_d6.hex_57.Thm_GlobalTheory_FirstMinimum_emb_mulVec
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_LevelQuotUnram_isUnit_nat
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_PerMove_emb_mulVec
import Theorems.hex_06.hex_6e.Thm_GlobalTheory_Specialise_LocAt_emb_injective
import Theorems.hex_b1.hex_86.Thm_GlobalTheory_UTrans_StrongApprox_emb_mem_stab
import Theorems.hex_37.hex_be.Thm_GlobalTheory_UTrans_StrongApprox_emb_mulVec
import Theorems.hex_73.hex_b4.Thm_GlobalTheory_UTrans_StrongApprox_emb_smul
import Theorems.hex_54.hex_4c.Thm_GlobalTheory_UTrans_StrongApprox_isUnit_nat
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox GlobalTheory.AdLat
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.SameSpace
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable {F} (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E)
variable [NumberField E] {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG)
  (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
include hL hsp
namespace GlobalTheory.EqCovol.SameSpace
theorem _root_.solution {M : ℕ} (hM : 0 < M) (γ : GL (Fin n) E) :
    embGL F γ ∈ cong (sgA c) ((emb F).mapMatrix G) (hat F (L : Set (Fin n → E))) M ↔
      IsU (c : E →+* E) G γ.1 ∧ γ.1.det = 1 ∧ (∀ x, x ∈ L ↔ γ.1 *ᵥ x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ L, γ.1 *ᵥ x - x = M • y := by
  have h1 := (hat_rational_points_and_approx F E n L hL hsp).1
  have hME : (M : E) ≠ 0 := by exact_mod_cast hM.ne'
  have hd : ((emb F).mapMatrix γ.1).det = 1 ↔ γ.1.det = 1 := by
    rw [← RingHom.map_det, ← map_one (emb F), (emb_injective F).eq_iff]
  have hst : ∀ A : Matrix (Fin n) (Fin n) E, (emb F).mapMatrix A ∈ stab (hat F (L : Set (Fin n → E))) ↔
      ∀ x ∈ L, A *ᵥ x ∈ L := fun A => ⟨fun h x hx => by
        rw [← h1, ← emb_mulVec]; exact h _ (Translate.fv_mem_hat hx), emb_mem_stab F⟩
  set A : Matrix (Fin n) (Fin n) E := (M : E)⁻¹ • (γ.1 - 1) with hA
  have eA : γ.1 = 1 + (M : E) • A := by rw [hA, smul_inv_smul₀ hME, add_sub_cancel]
  have eA' : (emb F).mapMatrix γ.1 = 1 + (M : RA F E) • (emb F).mapMatrix A := by
    rw [eA, map_add, map_one, emb_smul, map_natCast]
  have eAx : ∀ x, γ.1 *ᵥ x - x = M • (A *ᵥ x) := fun x => by
    rw [eA, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec, Nat.cast_smul_eq_nsmul]
  have h3 : (∃ B ∈ stab (hat F (L : Set (Fin n → E))), (emb F).mapMatrix γ.1 = 1 + (M : RA F E) • B) ↔
      ∀ x ∈ L, A *ᵥ x ∈ L := by
    rw [← hst]
    refine ⟨?_, fun h => ⟨_, h, eA'⟩⟩
    rintro ⟨B, hB, e⟩
    rw [eA', add_right_inj] at e
    rwa [(isUnit_nat F hM).smul_left_cancel.1 e]
  have h4 : (∀ x ∈ L, ∃ y ∈ L, γ.1 *ᵥ x - x = M • y) ↔ ∀ x ∈ L, A *ᵥ x ∈ L := by
    refine forall₂_congr fun x _ => ⟨?_, fun h => ⟨_, h, eAx x⟩⟩
    rintro ⟨y, hy, e⟩
    rw [eAx, ← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E] at e
    rwa [smul_right_injective _ hME e]
  rw [mem_cong, ← map_inv, embGL_val, embGL_val, isU_emb, hd, hst, h3, h4]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun h => ⟨fun h' x => ⟨fun hx => ?_,
    fun hx => ?_⟩, fun h' x hx => ?_⟩
  · rw [← sub_add_cancel (γ.1 *ᵥ x) x, eAx]
    exact add_mem (nsmul_mem (h x hx) M) hx
  · have := h' _ hx
    rwa [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  · rw [h', mulVec_mulVec, Units.mul_inv, one_mulVec]
    exact hx
end GlobalTheory.EqCovol.SameSpace
