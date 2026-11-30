-- Prove2me | solution 1 for GlobalTheory.Published.StrongApprox.not_isCompact_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:48.969134+00:00
-- url     : https://prove2.me/submissions/09eeb92e-0545-434d-95c3-6de6cd340410

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Theorems.hex_35.hex_7f.Thm_GlobalTheory_Published_StrongApprox_det_elt
import Theorems.hex_a3.hex_83.Thm_GlobalTheory_Published_StrongApprox_unitary_elt
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_Published_StrongApprox_evalV_single_same
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_Published_StrongApprox_not_isCompact_univ_Fv
import Theorems.hex_bc.hex_20.Thm_GlobalTheory_Published_StrongApprox_continuous_evalV
import Theorems.hex_1d.hex_ce.Thm_GlobalTheory_Published_StrongApprox_sigR_algebraMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.Published.StrongApprox
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hM : 2 ≤ M)
    (hJ : IsHermND σ J) (v : HeightOneSpectrum (𝓞 F)) (ε : AF F) (hε : evalV F v (sndA F ε) = 1)
    (e : AF F ⊗[F] E) (he : e * e = e) (hec : e * sigR (AF F) σ e = 0)
    (hsum : e + sigR (AF F) σ e = algebraMap (AF F) (AF F ⊗[F] E) ε) : ¬ IsCompact (SUSupp σ J ε) := by
  intro hc
  set c := sigR (AF F) σ with hcdef
  set ι := algebraMap (AF F) (AF F ⊗[F] E) with hι
  have hcι : ∀ t, c (ι t) = ι t := sigR_algebraMap σ
  have hcc : c (c e) = e := by
    have h := congrArg c hsum
    rw [map_add, hcι, ← hsum, add_comm] at h
    exact add_right_cancel h
  have hce : c e * c e = c e := by rw [← map_mul, he]
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin M, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hJ' : Formalism.UG.cT c (JR (F := F) (AF F) J) = JR (F := F) (AF F) J := by
    exact Matrix.ext fun a b => map_mem_HermR (AF F) σ J hJ.1 a b
  have hu : IsUnit (JR (F := F) (AF F) J).det := by
    unfold JR
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (IsUnit.mk0 _ hJ.2).map _
  have hKJ := Matrix.nonsing_inv_mul _ hu
  have hJK := Matrix.mul_nonsing_inv _ hu
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.2 (algebraMap F E).injective)
  have hφ1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  let lam : AF F ⊗[F] E →ₗ[AF F] AF F :=
    (TensorProduct.AlgebraTensorModule.rid F (AF F) (AF F)).toLinearMap ∘ₗ φ.baseChange (AF F)
  have hlam : ∀ t, lam (ι t) = t := by
    intro t
    simp [lam, hι, Algebra.TensorProduct.algebraMap_apply, hφ1]
  let cl : AF F ⊗[F] E →ₗ[AF F] AF F ⊗[F] E :=
    { toFun := c
      map_add' := map_add c
      map_smul' := fun t x => by
        rw [Algebra.smul_def, map_mul, hcι, RingHom.id_apply, Algebra.smul_def] }
  let L : AF F ⊗[F] E →ₗ[AF F] AF F := lam ∘ₗ (LinearMap.id + cl) ∘ₗ LinearMap.mulLeft (AF F) e
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  have hent : Continuous fun g : HA (AF F) σ J =>
      ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) i j :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  have hf := (continuous_evalV v).comp (hL.comp hent)
  refine not_isCompact_univ_Fv v ?_
  convert hc.image hf using 1
  symm
  rw [Set.eq_univ_iff_forall]
  intro y
  set t : AF F := pairA F 0 (singleV F v y) with ht
  have hab : (e * ι t) * (c e * ι t) = 0 := by linear_combination (ι t * ι t) * hec
  have hca : c (e * ι t) = c e * ι t := by rw [map_mul, hcι]
  have hcb : c (c e * ι t) = e * ι t := by rw [map_mul, hcι, hcc]
  have hdet := det_elt hKJ hij hab
  let g : HA (AF F) σ J :=
    (⟨Matrix.GeneralLinearGroup.mk'' _ (isUnit_iff_exists_inv.2 ⟨1, (mul_one _).trans hdet⟩), unitary_elt c hJ' hKJ hJK hij hab hca hcb⟩ : HR (AF F) σ J)
  have hg : ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) =
      elt (JR (F := F) (AF F) J) (JR (F := F) (AF F) J)⁻¹ i j (e * ι t) (c e * ι t) := rfl
  refine ⟨g, ⟨mem_SUAdelic.2 (by rw [hg, hdet]), fun p q => ?_⟩, ?_⟩
  · rw [hg, ← hι, ← hsum]
    simp only [elt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (ι t * Matrix.single i j (1 : AF F ⊗[F] E) p q) * (he + hec) -
      (ι t * ((JR (F := F) (AF F) J)⁻¹ * Matrix.single j i (1 : AF F ⊗[F] E) * JR (F := F) (AF F) J) p q) * (hce + hec)
  · have h1 : e * (elt (JR (F := F) (AF F) J) (JR (F := F) (AF F) J)⁻¹ i j (e * ι t) (c e * ι t)) i j = e * ι t := by
      simp only [elt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
        Matrix.single_apply_same]
      linear_combination (ι t) * he -
        (ι t * ((JR (F := F) (AF F) J)⁻¹ * Matrix.single j i (1 : AF F ⊗[F] E) * JR (F := F) (AF F) J) i j) * hec
    have h2 : L ((elt (JR (F := F) (AF F) J) (JR (F := F) (AF F) J)⁻¹ i j (e * ι t) (c e * ι t)) i j) = ε * t := by
      change lam (e * _ + c (e * _)) = _
      rw [h1, hca, ← add_mul, hsum, ← map_mul, hlam]
    change evalV F v (sndA F (L (((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) i j))) = y
    rw [hg, h2, map_mul, map_mul, hε, one_mul]
    exact evalV_single_same v y
end GlobalTheory.Published.StrongApprox
