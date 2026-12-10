-- Prove2me | solution 1 for Formalism.L2.Col.mhl_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:10.502204+00:00
-- url     : https://prove2.me/submissions/a6dfa4e2-1c3c-48e9-b8e4-463ddf234688

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_1d.hex_02.Thm_Formalism_L2_Col_conjPrime_conjPrime
import Theorems.hex_33.hex_40.Thm_Formalism_L2_Col_mhlPhi_surj
import Theorems.hex_cd.hex_c5.Thm_Formalism_L2_Col_mhl_mem_heckeSet
import Theorems.hex_20.hex_8d.Thm_Formalism_L2_Col_mhl_exists_adapted
import Theorems.hex_85.hex_3a.Thm_Formalism_L2_Col_mhl_ker_phi
import Theorems.hex_b9.hex_61.Thm_Formalism_L2_Col_mhl_decoRaw_loc
import Theorems.hex_51.hex_88.Thm_Formalism_L2_Col_mhl_loc_mem_St
import Theorems.hex_de.hex_7e.Thm_Formalism_L2_Col_mhl_isSplitSet_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_27.hex_ec.Thm_Formalism_L2_Col_IsHeckeNbr_eq_glue
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff
import Theorems.hex_dc.hex_f7.Thm_Formalism_L2_Col_rll_put_mem_UAd
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_ce.hex_f6.Thm_Formalism_L2_Col_updn_red_loc
import Theorems.hex_e8.hex_5f.Thm_Formalism_L2_DIV_frame_standard
import Theorems.hex_69.hex_ba.Thm_Formalism_L2_DIV_reduction_surjective_bis
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (ST SG : Finset (Pl E)) (hov : IsOver v Pb) (hov2 : ∀ Q : Pl E, IsOver v Q → Q = Pb ∨ Q = conjPrime₂ Pb)
    (hST : ∀ Q ∈ ST, ¬ IsOver v Q) (hSG : ∀ Q ∈ SG, ¬ IsOver v Q) (hsp : conjPrime₂ Pb ≠ Pb) (hk : k ≤ n) (x : UAd hc n)
    {d' : DecoSet E n ST SG} (hd' : d' ∈ (decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).heckeSet (conjPrime₂ Pb).asIdeal k) :
    ∃ κ : UAd hc n, (∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (κ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) ∧
      (κ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∧
      decoOf ST SG ((x * κ * mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d' := by
  classical
  set X : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hX
  set N := Formalism.UG.CS.globLat X (stdLat E n) with hN
  have hd0 : (decoOf ST SG X).1 = decoRaw ST SG X := rlc_decoOf_val hc n ST SG x.2
  obtain ⟨hnb, hf', hb'⟩ := hd'
  have hnbN : IsHeckeNbr (conjPrime₂ Pb).asIdeal k N d'.1.N := by
    have := hnb
    rw [hd0] at this
    exact this
  have hnb' := (isHeckeNbr_iff (conjPrime₂ Pb) k N d'.1.N).1 hnbN
  rw [conjPrime_conjPrime] at hnb'
  obtain ⟨h1, h2, ⟨φ⟩⟩ := hnb'
  have hPbmax := Pb.isMaximal
  letI : Field (𝓞 E ⧸ Pb.asIdeal) := Ideal.Quotient.field Pb.asIdeal
  let r := mhlPhi X Pb (le_refl n)
  have hr : Function.Surjective r := mhlPhi_surj hc x Pb (le_refl n)
  let K'' : Submodule (𝓞 E) N := (d'.1.N ⊓ N).comap N.subtype
  have hker : LinearMap.ker r ≤ K'' := by
    rintro ⟨z, hz⟩ hz0
    have hOk := decorated_lattice_exists hc n (∅ : Finset (Pl E)) {Pb} X x.2
    have hloc : z ∈ localization₂ Pb.asIdeal N := le_locP Pb _ hz
    have hbe : (decoRaw ∅ {Pb} X).be ⟨Pb, Finset.mem_singleton_self Pb⟩ z = 0 := by
      show (open Classical in if z ∈ localization₂ Pb.asIdeal (Formalism.UG.CS.globLat X (stdLat E n))
        then fun i => redA Pb (pullV X z i) else 0) = 0
      rw [if_pos hloc]
      funext i
      exact congrFun hz0 i
    have hPbN := hOk.be_ker ⟨Pb, Finset.mem_singleton_self Pb⟩ z hz hbe
    exact ⟨h2 hPbN, hz⟩
  let ψ₀ : (Fin n → 𝓞 E ⧸ Pb.asIdeal) →ₗ[𝓞 E] (Fin k → 𝓞 E ⧸ Pb.asIdeal) :=
    φ.toLinearMap ∘ₗ (quotMapSurj r hr K'' hker).symm.toLinearMap ∘ₗ (K''.map r).mkQ
  have hψ₀ : Function.Surjective ψ₀ :=
    φ.surjective.comp ((quotMapSurj r hr K'' hker).symm.surjective.comp (Submodule.mkQ_surjective _))
  let ψ : (Fin n → 𝓞 E ⧸ Pb.asIdeal) →ₗ[𝓞 E ⧸ Pb.asIdeal] (Fin k → 𝓞 E ⧸ Pb.asIdeal) :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective ψ₀
  obtain ⟨G, hG⟩ := mhl_exists_adapted hk ψ hψ₀
  have hdef : Formalism.L2.DIV.IsDefUnimod hc (1 : Matrix (Fin n) (Fin n) E) (Formalism.UG.stdLat (n := Fin n) (A := E) (𝓞 E)) := by
    have h := std_defUnimod hc n
    rw [stdLat_eq_ug] at h
    exact h
  let yG : ∀ PP : ↥({Pb} : Finset (Pl E)), GL (Fin n) (kP PP.1) := fun PP => (Finset.mem_singleton.1 PP.2).symm ▸ G
  obtain ⟨k', hk', hky⟩ := Formalism.L2.DIV.reduction_surjective_bis F E hc n 1 _ 1 {Pb} hdef (Formalism.L2.DIV.frame_standard F E n)
    (mhl_isSplitSet_single hsp) yG
  have hk'S : k' ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := hk'.2
  obtain ⟨yk, hyk, hyr⟩ := St_one_int hk'S
  have hred : ∀ i j, (G : Matrix (Fin n) (Fin n) (𝓞 E ⧸ Pb.asIdeal)) i j = resS F Pb (yk i j) := by
    intro i j
    have h := hky ⟨Pb, Finset.mem_singleton_self Pb⟩
    have hyG : yG ⟨Pb, Finset.mem_singleton_self Pb⟩ = G := rfl
    rw [Formalism.L2.DIV.redFn, Formalism.L2.DIV.extendOne_of_mem _ hk'S, hyG] at h
    rw [← h, hyr Pb i j]
  have hk'inv : k'⁻¹ ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := Subgroup.inv_mem _ hk'S
  let κ : UAd hc n := ⟨rll_put n v (bc (prV (E := E) v) k'⁻¹),
    rll_put_mem_UAd hc n v (afsplit_bc_mem hc.sig 1 v _ (Subgroup.inv_mem _ hk'.1))⟩
  refine ⟨κ, fun w hw => rll_put_ne n v w hw _, mhl_loc_mem_St hk'inv, ?_⟩
  set X' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := ((x * κ : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hX'
  have hX'e : X' = X * rll_put n v (bc (prV (E := E) v) k'⁻¹) := Subgroup.coe_mul _ _ _
  have hraw : decoRaw ST SG X' = decoRaw ST SG X := by
    rw [hX'e]
    exact mhl_decoRaw_loc (v := v) ST SG hST hSG X hk'S
  have hdx' : decoOf ST SG X' = decoOf ST SG X := by
    apply Subtype.ext
    rw [rlc_decoOf_val hc n ST SG (x * κ).2, hd0, hraw]
  have hN' : Formalism.UG.CS.globLat X' (stdLat E n) = N := congrArg Deco.N hraw
  have hmem := mhl_mem_heckeSet hc U k ST SG hov hov2 hST hSG hk (x * κ)
  rw [hdx'] at hmem
  set η : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := ((mhlEta hc n v U.hπ0 k : UAd hc n) :
    GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) with hη
  have hvX : bc (prV (E := E) v) X' = bc (prV (E := E) v) (X * k'⁻¹) := by
    rw [hX'e, map_mul, rll_put_self, ← map_mul]
  have hphi : ∀ (z : Fin n → E) (hz : z ∈ N),
      mhlPhi X' Pb hk ⟨z, hN' ▸ hz⟩ = ψ₀ (r ⟨z, hz⟩) := by
    intro z hz
    funext i
    have hzl : z ∈ localization₂ Pb.asIdeal (Formalism.UG.CS.globLat X' (stdLat E n)) := le_locP _ _ (hN' ▸ hz)
    have hint : ∀ j, iA F E (algebraMap (𝓞 E) E 1) * pullV X z j ∈ Formalism.L2.Herm.intAf F E := fun j => by
      rw [map_one, map_one, one_mul]
      exact (mem_globLat X z).1 hz j
    calc redA Pb (pullV X' z ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
        = redA Pb (pullV (X * k'⁻¹) z ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := updn_red_loc hov hvX hzl _
      _ = ∑ j, resS F Pb (yk ⟨i.1, lt_of_lt_of_le i.2 hk⟩ j) * redA Pb (pullV X z j) := by
          rw [pullV_mul_inv, mulVec_int_apply hyk]
          exact redA_sum Pb (one_notMem Pb) _ hint _
      _ = ((G : Matrix (Fin n) (Fin n) (𝓞 E ⧸ Pb.asIdeal)) *ᵥ r ⟨z, hz⟩) ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
          simp only [Matrix.mulVec, dotProduct, hred]
          rfl
      _ = ψ₀ (r ⟨z, hz⟩) i := hG _ i
  have hq : ∀ z : N, quotMapSurj r hr K'' hker (Submodule.Quotient.mk z) = Submodule.Quotient.mk (r z) := fun z => rfl
  have hψz : ∀ z : N, ψ₀ (r z) = φ (Submodule.Quotient.mk z) := by
    intro z
    show φ ((quotMapSurj r hr K'' hker).symm (Submodule.Quotient.mk (r z))) = _
    rw [← hq, LinearEquiv.symm_apply_apply]
  have hiff : ∀ (z : Fin n → E) (hz : z ∈ N), z ∈ Formalism.UG.CS.globLat (X' * η) (stdLat E n) ↔ z ∈ d'.1.N := by
    intro z hz
    have hk1 := mhl_ker_phi hc U k hov hov2 hk X'
    have e1 : (⟨z, hN' ▸ hz⟩ : Formalism.UG.CS.globLat X' (stdLat E n)) ∈ LinearMap.ker (mhlPhi X' Pb hk) ↔
        z ∈ Formalism.UG.CS.globLat (X' * η) (stdLat E n) ∧ z ∈ Formalism.UG.CS.globLat X' (stdLat E n) := by
      rw [hk1]
      rfl
    rw [LinearMap.mem_ker, hphi z hz, hψz, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at e1
    constructor
    · intro h
      exact (e1.2 ⟨h, hN' ▸ hz⟩).1
    · intro h
      exact (e1.1 ⟨h, hz⟩).1
  have hdN : (decoOf ST SG X).1.N = N := by rw [hd0]; rfl
  have hd''N : (decoOf ST SG ((x * κ * mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1.N =
      Formalism.UG.CS.globLat (X' * η) (stdLat E n) := by
    rw [rlc_decoOf_val hc n ST SG (x * κ * mhlEta hc n v U.hπ0 k).2]
    show Formalism.UG.CS.globLat _ (stdLat E n) = _
    rw [Subgroup.coe_mul]
  have hinf : (decoOf ST SG ((x * κ * mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1.N ⊓ N =
      d'.1.N ⊓ N := by
    rw [hd''N]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hiff z h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hiff z h2).2 h1, h2⟩
  obtain ⟨hnb'', hf'', hb''⟩ := hmem
  have hsp' : conjPrime₂ (conjPrime₂ Pb) ≠ conjPrime₂ Pb := by
    rw [conjPrime_conjPrime]
    exact Ne.symm hsp
  have e₁ := IsHeckeNbr.eq_glue (decoOf ST SG X).2.lat (decoOf ST SG X).2.uni
    (decoOf ST SG ((x * κ * mhlEta hc n v U.hπ0 k : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).2.uni (conjPrime₂ Pb) hsp' hnb''
  have e₂ := IsHeckeNbr.eq_glue (decoOf ST SG X).2.lat (decoOf ST SG X).2.uni d'.2.uni (conjPrime₂ Pb) hsp' hnb
  rw [hdN] at e₁ e₂
  apply Subtype.ext
  apply Deco.ext
  · rw [e₁, e₂, hinf]
  · rw [hf'', hf']
  · rw [hb'', hb']
end Formalism.L2.Col
