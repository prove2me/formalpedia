-- Prove2me | solution 1 for Formalism.IndefR.Fin.idem_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:26.440717+00:00
-- url     : https://prove2.me/submissions/82aea9be-e7ee-4f72-a93a-59381f129d9b

import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
import Theorems.hex_f8.hex_c8.Thm_Formalism_IndefR_Fin_finPart_phiE
import Theorems.hex_89.hex_83.Thm_Formalism_IndefR_Fin_finPart_incA
import Theorems.hex_cf.hex_55.Thm_Formalism_IndefR_Fin_mul_e_of
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b9.hex_61.Thm_Formalism_IndefR_Fin_cA_incA
import Theorems.hex_06.hex_2c.Thm_Formalism_IndefR_Fin_cA_phiE
import Theorems.hex_5e.hex_1b.Thm_Formalism_IndefR_Fin_compV_incA
import Theorems.hex_bf.hex_87.Thm_Formalism_IndefR_Fin_compV_int
import Theorems.hex_4f.hex_2b.Thm_Formalism_IndefR_Fin_compV_phiE
import Theorems.hex_21.hex_13.Thm_Formalism_IndefR_Fin_emb_exists
import Theorems.hex_b8.hex_c1.Thm_Formalism_IndefR_Fin_fixed_int
import Theorems.hex_f8.hex_46.Thm_Formalism_IndefR_Fin_incA_alg
import Theorems.hex_b9.hex_6a.Thm_Formalism_IndefR_Fin_phiE_add
import Theorems.hex_f0.hex_32.Thm_Formalism_IndefR_Fin_phiE_mul
import Theorems.hex_70.hex_13.Thm_Formalism_IndefR_Fin_phiE_smul
import Theorems.hex_83.hex_39.Thm_Formalism_IndefR_Fin_phiE_sub
import Theorems.hex_b9.hex_ac.Thm_Formalism_IndefR_Fin_phiE_zero
import Theorems.hex_cc.hex_bc.Thm_Formalism_IndefR_Fin_roots_exist
import Theorems.hex_77.hex_da.Thm_Formalism_IndefR_Fin_sglV_int
import Theorems.hex_8e.hex_72.Thm_Formalism_IndefR_Fin_split_datum
import Theorems.hex_ef.hex_d6.Thm_Formalism_IndefR_Fin_val_coe_lt_one_iff
import Theorems.hex_64.hex_72.Thm_Formalism_IndefR_Fin_val_emb_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin
theorem _root_.solution (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : ¬ Lev.IsConjPl (D := D) P P)
    (v : HeightOneSpectrum (𝓞 D.host.F))
    (hv : P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.asIdeal) :
    ∃ (e : AE D) (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F), Formalism.L2.NTheta.IsIdemAt e P ∧
      IsPlaceIdem D v (sA v 1) ∧ e + cA D e = phiE v 1 ∧
      (∀ z : AE D, z * e = e * phiE v (compV v ι (finPart D z))) ∧ compV v ι (finPart D e) = 1 := by
  obtain ⟨b, tO, NO, hbP, hbsP, ht, hN, htv, hNv⟩ := split_datum P hP v hv
  obtain ⟨r₁, r₂, hsum, hprod, hr₁, hr₂⟩ := roots_exist v tO NO hNv htv
  obtain ⟨t', ht'⟩ : ∃ t', t' = algebraMap D.host.F (v.adicCompletion D.host.F) (tO : D.host.F) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = algebraMap D.host.F (v.adicCompletion D.host.F) (NO : D.host.F) := ⟨_, rfl⟩
  have hsum' : r₁ + r₂ = t' := by rw [ht']; exact hsum
  have hprod' : r₁ * r₂ = N' := by rw [hN']; exact hprod
  have hbne : star (b : D.host.E) ≠ b := by
    intro h; apply hbsP
    have : starO b = b := FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E h
    rw [this]; exact hbP
  have hr : r₁ ^ 2 - ((tO : D.host.F) : v.adicCompletion D.host.F) * r₁ +
      ((NO : D.host.F) : v.adicCompletion D.host.F) = 0 := by
    rw [← hsum, ← hprod]; ring
  obtain ⟨ι, hι, hadj⟩ := emb_exists v (b : D.host.E) tO NO ht hN hbne r₁ hr
  have hd : r₁ - r₂ ≠ 0 := by
    intro h
    have h' : r₁ = r₂ := sub_eq_zero.1 h
    rw [h', hr₂] at hr₁
    exact lt_irrefl _ hr₁
  obtain ⟨y₀, hy⟩ : ∃ y₀ : v.adicCompletion D.host.F, y₀ * (r₁ - r₂) = 1 := ⟨(r₁ - r₂)⁻¹, inv_mul_cancel₀ hd⟩
  obtain ⟨x₀, hx⟩ : ∃ x₀ : v.adicCompletion D.host.F, x₀ = -r₂ * y₀ := ⟨_, rfl⟩

  have f1 : x₀ * x₀ - N' * (y₀ * y₀) - x₀ = 0 := by
    rw [hx, ← hprod']; linear_combination (-(r₂ * y₀)) * hy
  have f2 : x₀ * y₀ + x₀ * y₀ + t' * (y₀ * y₀) - y₀ = 0 := by
    rw [hx, ← hsum']; linear_combination y₀ * hy
  have f3 : x₀ * x₀ + t' * (x₀ * y₀) + N' * (y₀ * y₀) = 0 := by
    rw [hx, ← hsum', ← hprod']; ring
  have f4 : x₀ + x₀ + t' * y₀ = 1 := by
    rw [hx, ← hsum']; linear_combination hy
  have f5 : x₀ + y₀ * r₁ = 1 := by
    rw [hx]; linear_combination hy
  have f6 : x₀ + t' * y₀ - y₀ * r₁ = 0 := by
    rw [hx, ← hsum']; ring
  have f7 : x₀ * r₁ + N' * y₀ = 0 := by
    rw [hx, ← hprod']; ring

  obtain ⟨u, hu0⟩ : ∃ u : AE D, u = incA D (b : D.host.E) := ⟨_, rfl⟩
  obtain ⟨Tt, hTt⟩ : ∃ Tt : AE D, Tt = algebraMap D.host.F (AE D) (tO : D.host.F) := ⟨_, rfl⟩
  obtain ⟨Nn, hNn⟩ : ∃ Nn : AE D, Nn = algebraMap D.host.F (AE D) (NO : D.host.F) := ⟨_, rfl⟩
  have hu : u * u = Tt * u - Nn := by
    have hbb : (b : D.host.E) * b = algebraMap D.host.F D.host.E (tO : D.host.F) * b -
        algebraMap D.host.F D.host.E (NO : D.host.F) := by rw [ht, hN]; ring
    rw [hu0, hTt, hNn, ← map_mul, hbb, map_sub, map_mul, incA_alg, incA_alg]
  have hcu : cA D u = Tt - u := by
    have hs : star (b : D.host.E) = algebraMap D.host.F D.host.E (tO : D.host.F) - b := by rw [ht]; ring
    rw [hu0, hTt, cA_incA, hs, map_sub, incA_alg]
  have sT : ∀ a, Tt * phiE v a = phiE v (t' * a) := fun a => by rw [hTt, ht', phiE_smul]
  have sN : ∀ a, Nn * phiE v a = phiE v (N' * a) := fun a => by rw [hNn, hN', phiE_smul]
  have m : ∀ a c, phiE v a * phiE v c = phiE v (a * c) := fun a c => (phiE_mul v a c).symm
  have g1 : phiE v (x₀ * x₀) - phiE v (N' * (y₀ * y₀)) - phiE v x₀ = 0 := by
    have := congrArg (phiE v) f1; rwa [phiE_sub, phiE_sub, phiE_zero] at this
  have g2 : phiE v (x₀ * y₀) + phiE v (x₀ * y₀) + phiE v (t' * (y₀ * y₀)) - phiE v y₀ = 0 := by
    have := congrArg (phiE v) f2; rwa [phiE_sub, phiE_add, phiE_add, phiE_zero] at this
  have g3 : phiE v (x₀ * x₀) + phiE v (t' * (x₀ * y₀)) + phiE v (N' * (y₀ * y₀)) = 0 := by
    have := congrArg (phiE v) f3; rwa [phiE_add, phiE_add, phiE_zero] at this
  have g4 : phiE v x₀ + phiE v x₀ + phiE v (t' * y₀) = phiE v 1 := by
    have := congrArg (phiE v) f4; rwa [phiE_add, phiE_add] at this
  have g5 : phiE v x₀ + phiE v (y₀ * r₁) = phiE v 1 := by
    have := congrArg (phiE v) f5; rwa [phiE_add] at this
  have g6 : phiE v x₀ + phiE v (t' * y₀) - phiE v (y₀ * r₁) = 0 := by
    have := congrArg (phiE v) f6; rwa [phiE_sub, phiE_add, phiE_zero] at this
  have g7 : phiE v (x₀ * r₁) + phiE v (N' * y₀) = 0 := by
    have := congrArg (phiE v) f7; rwa [phiE_add, phiE_zero] at this

  obtain ⟨e, he⟩ : ∃ e : AE D, e = phiE v x₀ + phiE v y₀ * u := ⟨_, rfl⟩
  have hee : e * e = e := by
    rw [he]
    linear_combination (phiE v y₀ * phiE v y₀) * hu + m x₀ x₀ + (2 * u) * m x₀ y₀ + (Tt * u - Nn) * m y₀ y₀ +
      u * sT (y₀ * y₀) - sN (y₀ * y₀) + g1 + u * g2
  have hce : cA D e = phiE v x₀ + phiE v y₀ * (Tt - u) := by
    rw [he, map_add, map_mul, cA_phiE, cA_phiE, hcu]
  have hec : e * cA D e = 0 := by
    rw [hce, he]
    linear_combination (-(phiE v y₀ * phiE v y₀)) * hu + m x₀ x₀ + Tt * m x₀ y₀ + Nn * m y₀ y₀ + sT (x₀ * y₀) +
      sN (y₀ * y₀) + g3
  have hsume : e + cA D e = algebraMap (AF D.host.F) (AE D) (sA v 1) := by
    show e + cA D e = phiE v 1
    rw [hce, he]
    linear_combination sT y₀ + g4
  have hplace : IsPlaceIdem D v (sA v 1) := ⟨sglV v 1, rfl, sglV_same v 1, fun w hw => sglV_ne v 1 hw⟩

  have hcompe : compV v ι (finPart D e) = 1 := by
    rw [he, map_add, map_mul, map_add, map_mul, compV_phiE, compV_phiE, hu0, compV_incA, hι]
    exact f5
  have hιF : ∀ f : 𝓞 D.host.F, ι (algebraMap D.host.F D.host.E (f : D.host.F)) =
      ((f : D.host.F) : v.adicCompletion D.host.F) := fun f => ι.commutes _
  have hιs : ι (star (b : D.host.E)) = r₂ := by
    have hs : star (b : D.host.E) = algebraMap D.host.F D.host.E (tO : D.host.F) - b := by rw [ht]; ring
    rw [hs, map_sub, hιF, hι, ← hsum]; ring

  have hfwd : ∀ x : 𝓞 D.host.E, x ∈ P.asIdeal → Valued.v (ι (x : D.host.E)) < 1 := by
    intro x hxP
    have hz : x * starO b ∈ P.asIdeal := P.asIdeal.mul_mem_right _ hxP
    have hzs : starO (x * starO b) ∈ P.asIdeal := by
      have : starO (x * starO b) = b * starO x := by
        apply FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E
        show star ((x : D.host.E) * star (b : D.host.E)) = (b : D.host.E) * star (x : D.host.E)
        rw [star_mul, star_star]
      rw [this]; exact P.asIdeal.mul_mem_right _ hbP
    obtain ⟨TF, hTF⟩ := fixed_int (x * starO b + starO (x * starO b)) (by
      show star ((x : D.host.E) * star (b : D.host.E) + star ((x : D.host.E) * star (b : D.host.E))) = _
      rw [star_add, star_star, add_comm]; rfl)
    obtain ⟨MF, hMF⟩ := fixed_int (x * starO b * starO (x * starO b)) (by
      show star ((x : D.host.E) * star (b : D.host.E) * star ((x : D.host.E) * star (b : D.host.E))) = _
      rw [star_mul, star_star]; rfl)
    have hTFv : TF ∈ v.asIdeal := by
      rw [← hv, Ideal.mem_comap]
      have : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) TF = x * starO b + starO (x * starO b) :=
        FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E hTF
      rw [this]; exact P.asIdeal.add_mem hz hzs
    have hMFv : MF ∈ v.asIdeal := by
      rw [← hv, Ideal.mem_comap]
      have : algebraMap (𝓞 D.host.F) (𝓞 D.host.E) MF = x * starO b * starO (x * starO b) :=
        FaithfulSMul.algebraMap_injective (𝓞 D.host.E) D.host.E hMF
      rw [this]; exact P.asIdeal.mul_mem_right _ hz
    obtain ⟨z, hz0⟩ : ∃ z : D.host.E, z = (x : D.host.E) * star (b : D.host.E) := ⟨_, rfl⟩
    have hzq : ι z * ι z = ((TF : D.host.F) : v.adicCompletion D.host.F) * ι z - ((MF : D.host.F) : v.adicCompletion D.host.F) := by
      rw [← hιF, ← hιF, ← map_mul, ← map_mul, ← map_sub]
      congr 1
      have e1 : algebraMap D.host.F D.host.E (TF : D.host.F) = z + star z := by rw [hz0]; exact hTF
      have e2 : algebraMap D.host.F D.host.E (MF : D.host.F) = z * star z := by rw [hz0]; exact hMF
      rw [e1, e2]; ring
    have hvz : Valued.v (ι z) < 1 := by
      have hT : Valued.v (((TF : D.host.F) : v.adicCompletion D.host.F)) < 1 := (val_coe_lt_one_iff v TF).2 hTFv
      have hM : Valued.v (((MF : D.host.F) : v.adicCompletion D.host.F)) < 1 := (val_coe_lt_one_iff v MF).2 hMFv
      have hzle : Valued.v (ι z) ≤ 1 := by
        rw [hz0]
        exact val_emb_le v ι (x * starO b)
      have hsq : Valued.v (ι z * ι z) < 1 := by
        rw [hzq]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hM)
        rw [Valuation.map_mul]
        exact lt_of_lt_of_le (mul_lt_one_of_lt_of_le hT hzle) le_rfl
      by_contra hge
      push Not at hge
      rw [Valuation.map_mul] at hsq
      exact absurd (one_le_mul hge hge) (not_le.2 hsq)
    rw [hz0, map_mul, hιs, Valuation.map_mul, hr₂, mul_one] at hvz
    exact hvz
  have hιP : ∀ x : 𝓞 D.host.E, x ∈ P.asIdeal ↔ Valued.v (ι (x : D.host.E)) < 1 := by
    intro x
    refine ⟨hfwd x, fun hlt => ?_⟩
    by_contra hxP
    obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hxP
    have h1 : ι ((y : D.host.E) * x) + ι (i : D.host.E) = 1 := by
      rw [← map_add]
      have : ((y : D.host.E) * x + i) = 1 := by exact_mod_cast congrArg (fun w : 𝓞 D.host.E => (w : D.host.E)) hyi
      rw [this, map_one]
    have h2 : Valued.v (ι ((y : D.host.E) * x)) < 1 := by
      rw [map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (val_emb_le v ι y)) hlt
    have h3 := hfwd i hi
    have h4 : Valued.v (ι ((y : D.host.E) * x) + ι (i : D.host.E)) < 1 :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h3)
    rw [h1, Valuation.map_one] at h4
    exact lt_irrefl _ h4

  have hid : ∀ w : D.host.E, e * incA D w = e * phiE v (ι w) := by
    intro w
    have hw : w ∈ Algebra.adjoin D.host.F {(b : D.host.E)} := by rw [hadj]; exact Algebra.mem_top
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [← hu0, hι, he]
      linear_combination phiE v y₀ * hu + u * sT y₀ - u * m y₀ r₁ + u * g6 - m x₀ r₁ - sN y₀ - g7
    | algebraMap f =>
      rw [incA_alg, AlgHom.commutes, he]
      have s1 := phiE_smul v f x₀
      have s2 := phiE_smul v f y₀
      have m1 : phiE v x₀ * phiE v (algebraMap D.host.F (v.adicCompletion D.host.F) f) =
          phiE v (algebraMap D.host.F (v.adicCompletion D.host.F) f * x₀) := by rw [mul_comm _ x₀, phiE_mul]
      have m2 : phiE v y₀ * phiE v (algebraMap D.host.F (v.adicCompletion D.host.F) f) =
          phiE v (algebraMap D.host.F (v.adicCompletion D.host.F) f * y₀) := by rw [mul_comm _ y₀, phiE_mul]
      linear_combination s1 + u * s2 - m1 - u * m2
    | add x y _ _ hx hy =>
      rw [map_add, mul_add, hx, hy, map_add, phiE_add, mul_add]
    | mul x y _ _ hx hy =>
      calc e * incA D (x * y) = (e * incA D x) * incA D y := by rw [map_mul, mul_assoc]
        _ = (e * phiE v (ι x)) * incA D y := by rw [hx]
        _ = (e * incA D y) * phiE v (ι x) := by ring
        _ = (e * phiE v (ι y)) * phiE v (ι x) := by rw [hy]
        _ = e * phiE v (ι (x * y)) := by rw [map_mul ι, phiE_mul]; ring
  have hy1 : Valued.v y₀ = 1 := by
    have h12 : Valued.v (r₁ - r₂) = 1 := by rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hr₂]; exact hr₁), hr₂]
    have := congrArg Valued.v hy
    rwa [Valuation.map_mul, h12, mul_one, Valuation.map_one] at this
  have hx1 : Valued.v x₀ = 1 := by rw [hx, Valuation.map_mul, Valuation.map_neg, hr₂, hy1, mul_one]
  have heps : e * phiE v 1 = e := by
    have h : e * (e + cA D e) = e * phiE v 1 := by rw [hsume]; rfl
    rw [mul_add, hee, hec, add_zero] at h
    exact h.symm
  have hz := mul_e_of v e ι hid heps
  refine ⟨e, ι, ⟨⟨hee, hec, v, sA v 1, hplace, hsume⟩, ?_⟩, hplace, hsume, hz, hcompe⟩
  intro x hx0
  have hxE : (x : D.host.E) ≠ 0 := by exact_mod_cast hx0
  have hιx : ι (x : D.host.E) ≠ 0 := (map_ne_zero ι).2 hxE
  have hcomp : compV v ι (finPart D (e * incA D ((x : D.host.E)⁻¹))) = (ι (x : D.host.E))⁻¹ := by
    rw [map_mul, map_mul, hcompe, compV_incA, one_mul, map_inv₀]
  constructor
  · intro hxP hmem
    have h1 := compV_int v ι hmem
    rw [hcomp, map_inv₀] at h1
    have h2 := hfwd x hxP
    have hne : Valued.v (ι (x : D.host.E)) ≠ 0 := (Valuation.ne_zero_iff _).2 hιx
    have h4 : 1 ≤ Valued.v (ι (x : D.host.E)) := by
      have h5 := mul_le_mul' h1 (le_refl (Valued.v (ι (x : D.host.E))))
      rwa [inv_mul_cancel₀ hne, one_mul] at h5
    exact absurd h2 (not_lt.2 h4)
  · intro hnot
    by_contra hxP
    apply hnot
    have hv1 : Valued.v (ι (x : D.host.E)) = 1 :=
      le_antisymm (val_emb_le v ι x) (not_lt.1 fun h => hxP ((hιP x).2 h))
    obtain ⟨c, hc⟩ : ∃ c, c = ι ((x : D.host.E)⁻¹) := ⟨_, rfl⟩
    have hc1 : Valued.v c = 1 := by rw [hc, map_inv₀, map_inv₀, hv1, inv_one]
    rw [hid, ← hc, he, add_mul, mul_assoc, mul_comm u, ← mul_assoc, ← phiE_mul, ← phiE_mul, map_add, map_mul,
      finPart_phiE, finPart_phiE, hu0, finPart_incA, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    refine add_mem (AddSubgroup.subset_closure ⟨sglV v (x₀ * c), sglV_int v ?_, 1, by simp⟩)
      (AddSubgroup.subset_closure ⟨sglV v (y₀ * c), sglV_int v ?_, b, rfl⟩)
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, hx1, hc1, mul_one]
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, hy1, hc1, mul_one]
end Formalism.IndefR.Fin
