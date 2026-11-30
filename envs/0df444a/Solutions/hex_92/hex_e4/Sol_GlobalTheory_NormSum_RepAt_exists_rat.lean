-- Prove2me | solution 1 for GlobalTheory.NormSum.RepAt.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:18.905258+00:00
-- url     : https://prove2.me/submissions/5337d323-93ef-4dd5-987d-60b851f1cbc5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Theorems.hex_ed.hex_1c.Thm_GlobalTheory_NormSum_RepAt_unit_of_integral
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_NormSum_RepAt_exists_unit_det
import Theorems.hex_cf.hex_84.Thm_GlobalTheory_NormSum_RepAt_normOne_infinite
import Theorems.hex_6b.hex_12.Thm_GlobalTheory_NormSum_RepAt_mat_inv
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom
import Theorems.hex_4f.hex_13.Thm_GlobalTheory_NormSum_RepAt_approx
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_NormSum_RepAt_unit_intAd
import Theorems.hex_b3.hex_89.Thm_GlobalTheory_NormSum_RepAt_incInt_integral
import Theorems.hex_4f.hex_ad.Thm_GlobalTheory_NormSum_RepAt_eps_mul_nat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_61.hex_78.Thm_Formalism_UG_P_afsplitC_apply
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_61.hex_c5.Thm_Formalism_UG_P_afsplit_eps_idem
import Theorems.hex_71.hex_cf.Thm_Formalism_UG_P_afsplit_eps_int
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem
import Theorems.hex_d2.hex_2d.Thm_Formalism_UG_P_afsplit_prV_eps
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_03.hex_80.Thm_Formalism_UG_P_afsplit_sigR_eps
import Theorems.hex_93.hex_ba.Thm_Formalism_UG_P_csScale_sigR_incl
import Theorems.hex_67.hex_d8.Thm_Formalism_UG_P_csScale_sigR_mem
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_87.hex_91.Thm_GlobalTheory_NormOneInfinite_normOne_infinite
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_9d.hex_03.Thm_P2M_GlobalTheory_UnRep_WeakApprox_map_smul___9facef897ec7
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.RepAt
theorem _root_.solution (c : E →ₐ[F] E) (hc : ∀ x, c (c x) = x) (hne : ∃ z, c z ≠ z)
    (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : 0 < p) (hpv : (p : 𝓞 F) ∈ v.asIdeal) {n : ℕ}
    (g : Matrix (Fin n) (Fin n) 𝒜) (hg : (g.map (sigR c 𝔸))ᵀ * g = 1) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γ * (γ.map c)ᵀ = 1 ∧
      ∀ i j, afsplitEps E v * (γ.map ιA * g) i j ∈ 𝒮 := by
  have hσσ : ∀ x, sigR c 𝔸 (sigR c 𝔸 x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a y => simp [sigR, hc]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h1 : (1 : Matrix (Fin n) (Fin n) E).map ιA = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  haveI : Nontrivial (E ⊗[F] v.adicCompletion F) :=
    (Algebra.TensorProduct.includeRight_injective (R := F) (A := E) (B := v.adicCompletion F)
      (algebraMap F E).injective).nontrivial
  haveI : IsArtinianRing (E ⊗[F] v.adicCompletion F) := by
    haveI : IsArtinianRing (v.adicCompletion F ⊗[F] E) := IsArtinianRing.of_finite (v.adicCompletion F) _
    exact (Algebra.TensorProduct.comm F (v.adicCompletion F) E).surjective.isArtinianRing
  set h := (g.map (sigR c 𝔸))ᵀ with hh
  obtain ⟨lam, ⟨hl1, hl2⟩, hu⟩ := exists_unit_det (inclE (F := F) (E := E) (v.adicCompletion F))
    (h.map (prV (E := E) v)) _ (normOne_infinite (c : E →+* E) hc hne)
  have hu' : IsUnit (1 + ιA lam • (afsplitEps E v • h +
      (1 - afsplitEps E v) • (1 : Matrix (Fin n) (Fin n) 𝒜))).det := by
    have e : 1 + ιA lam • (afsplitEps E v • h + (1 - afsplitEps E v) • (1 : Matrix (Fin n) (Fin n) 𝒜)) =
        afsplitC v (1 + inclE (F := F) (E := E) (v.adicCompletion F) lam • h.map (prV (E := E) v))
          (ιA (1 + lam) • 1) := by
      have e1 : 1 + inclE (F := F) (E := E) (v.adicCompletion F) lam • h.map (prV (E := E) v) =
          (1 + ιA lam • h).map (prV (E := E) v) := by
        rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
          GlobalTheory.UnRep.WeakApprox.map_smul'', afsplit_prV_inclE]
      ext i j
      rw [e1, afsplitC_apply, Matrix.map_apply, afsplit_decomp, map_add, map_one]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine Matrix.isUnit_det_of_right_inverse (B := afsplitC v
      (1 + inclE (F := F) (E := E) (v.adicCompletion F) lam • h.map (prV (E := E) v))⁻¹ (ιA (1 + lam)⁻¹ • 1)) ?_
    rw [afsplitC_mul, Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
      mul_inv_cancel₀ hl2, map_one, one_smul, mul_one, afsplitC_one]
  obtain ⟨γ, hγ, X, hX, e⟩ := GlobalTheory.UnRep.WeakApprox.core ιA (c : E →+* E) (sigR c 𝔸) (csScale_sigR_incl c) hc hσσ
    (1 : Matrix (Fin n) (Fin n) E)
    (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]) (by simp) two_ne_zero
    (matIn 𝒮 n)
    (fun M => by
      choose m hm0 hm using fun ij : Fin n × Fin n => denom (M ij.1 ij.2)
      refine ⟨∏ ij, m ij, Finset.prod_pos fun ij _ => hm0 ij, fun i j => ?_⟩
      rw [Matrix.smul_apply, nsmul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), Nat.cast_mul,
        mul_assoc]
      exact mul_mem (natCast_mem _ _) (hm (i, j)))
    (afsplitEps E v) (afsplit_eps_idem v) (afsplit_sigR_eps c v)
    (fun h0 => by
      have := afsplit_prV_eps (E := E) v
      rw [h0, map_zero] at this
      exact zero_ne_one this)
    (fun X hX i j => mul_mem (afsplit_eps_int v) (hX i j)) p hp
    (fun X hX => by
      let a : intAd F := ⟨afsplitI v p, afsplitI_mem_intAd v _ (natCast_mem _ _)⟩
      obtain ⟨W, hW, e⟩ := mat_inv 𝒮 (incInt a)
        (unit_of_integral _ incInt_integral a (unit_intAd v p hpv a rfl)) X hX
      refine ⟨W, hW, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul 𝒜, smul_smul, eps_mul_nat]
      exact e)
    (fun M D hD => by
      choose y o ho hyo using fun i j => approx (M i j) D hD
      refine ⟨Matrix.of y, Matrix.of o - ((Matrix.of o).map (sigR c 𝔸))ᵀ,
        fun i j => sub_mem (ho i j) (csScale_sigR_mem c (ho j i)), ?_⟩
      rw [h1, inv_one, one_mul, mul_one, one_mul, mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.smul_apply, nsmul_eq_mul]
      rw [hyo i j, hyo j i, map_add, map_mul, map_natCast]
      ring)
    g h hg
    (by
      have e2 : h.map (sigR c 𝔸) = gᵀ := by ext i j; exact hσσ _
      rw [h1, mul_one, e2, ← Matrix.transpose_mul, mul_eq_one_comm.1 hg, Matrix.transpose_one])
    lam hl1 hu' 1 one_pos
  refine ⟨γ, ?_, fun i j => ?_⟩
  · rw [mul_one] at hγ
    have := congrArg Matrix.transpose (mul_eq_one_comm.1 hγ)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
    exact this
  · have e1 := congrFun (congrFun e i) j
    rw [one_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub, sub_eq_iff_eq_add] at e1
    rw [e1]
    exact add_mem (hX i j) (mul_mem (afsplit_eps_int v) (afsplit_one_mem _ i j))
end GlobalTheory.NormSum.RepAt
