-- Prove2me | solution 1 for GlobalTheory.UnRep.FullReps.exists_supp_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:16:46.956893+00:00
-- url     : https://prove2.me/submissions/dec833da-6e32-4ce4-a3a1-2577978bae27

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryClassNumberDecomposition
import Definitions.hex_ba.hex_85.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupportStatement
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Theorems.hex_a9.hex_13.Thm_GlobalTheory_UnRep_FullReps_Bd_of_sub_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_20.Thm_GlobalTheory_AdLat_Translate_hat_smul_int
import Theorems.hex_40.hex_79.Thm_GlobalTheory_AdLat_adele_add_integral
import Theorems.hex_76.hex_46.Thm_GlobalTheory_AdLat_adele_mul_integral
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_exists_eq_algebraMap_add_nsmul
import Theorems.hex_02.hex_87.Thm_GlobalTheory_AdLat_mem_range_iff_adele_integral
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_UnRep_SmallMat_nsmul_tmul_one
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_UnRep_exists_denominator_primes_prescribed
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_UnRep_idempotent_adeles_small_matrices
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.FullReps
open GlobalTheory.AdLat.Translate GlobalTheory.UnRep.SmallMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]
namespace GlobalTheory.UnRep.FullReps
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (e : FiniteAdeleRing (𝓞 F) F)
    (M : Matrix (Fin n) (Fin n) (RA F E)) (hM : (e ⊗ₜ[F] (1 : E) : RA F E) • (M - 1) = M - 1) :
    ∃ s : 𝓞 F, s ≠ 0 ∧ (∀ v : HeightOneSpectrum (𝓞 F), s ∈ v.asIdeal → e v ≠ 0) ∧
      Bd L (algebraMap (𝓞 F) (𝓞 E) s) M := by
  obtain ⟨d, hd, hb⟩ := (idempotent_adeles_small_matrices F E n L hL hsp).2.1 (M - 1)
  have hK : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  set b : FiniteAdeleRing (𝓞 F) F := algebraMap F (FiniteAdeleRing (𝓞 F) F) (d : F)⁻¹ * e with hbdef
  have hbe : e = d • b := by
    rw [hbdef, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (FiniteAdeleRing (𝓞 F) F)),
      ← map_mul, mul_inv_cancel₀ hK, map_one, one_mul]
  have hb0 : ∀ v, e v = 0 → b v = 0 := fun v hv => by
    change _ * e v = 0
    rw [hv, mul_zero]
  clear_value b
  obtain ⟨x, a, ha, hx⟩ := exists_eq_algebraMap_add_nsmul F 1 one_pos b
  rw [one_smul] at hx
  obtain ⟨s, hs0, hs, hsx⟩ := exists_denominator_primes_prescribed F
    (fun P => ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal = P → e v ≠ 0) Unit (fun _ => x) (by
      intro _ v hv
      have hv' : e v = 0 := by
        by_contra h
        exact hv fun w hw => by rwa [HeightOneSpectrum.ext hw]
      have h1 : algebraMap F (FiniteAdeleRing (𝓞 F) F) x v + a v = 0 := by
        rw [← hb0 v hv', hx]; rfl
      have h2 : algebraMap F (FiniteAdeleRing (𝓞 F) F) x v ∈ v.adicCompletionIntegers F := by
        rw [eq_neg_of_add_eq_zero_left h1]; exact neg_mem (ha v)
      simpa only [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using h2)
  obtain ⟨y, hy⟩ := hsx ()
  refine ⟨s, hs0, fun v hv => hs _ v.isPrime hv v rfl, Bd.of_sub_one fun z hz => ?_⟩
  have hint : ∀ v, (algebraMap F (FiniteAdeleRing (𝓞 F) F) (s : F) * b) v ∈ v.adicCompletionIntegers F := by
    intro v
    rw [hx, mul_add, ← map_mul, hy]
    exact adele_add_integral F ((mem_range_iff_adele_integral F _).1 ⟨y, rfl⟩ v)
      (adele_mul_integral F ((mem_range_iff_adele_integral F _).1 ⟨s, rfl⟩ v) (ha v))
  have := hat_smul_int hint (hb z hz)
  convert this using 1
  conv_lhs => rw [← hM, hbe, nsmul_tmul_one, Matrix.smul_mulVec, smul_assoc, ← smul_comm d]
  rw [← smul_comm d, smul_smul]
  congr 2
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← Algebra.smul_def, TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]
  rfl
end GlobalTheory.UnRep.FullReps
