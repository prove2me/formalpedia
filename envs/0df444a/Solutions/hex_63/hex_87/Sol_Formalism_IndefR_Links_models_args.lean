-- Prove2me | solution 1 for Formalism.IndefR.Links.models_args
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:06.917527+00:00
-- url     : https://prove2.me/submissions/7071ccfc-4dac-4e3c-9d2e-efd048140349

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_23.hex_1d.Thm_Formalism_IndefR_Links_hermPos_mono
import Theorems.hex_79.hex_dd.Thm_Formalism_IndefR_Links_hermPos_of_ipOn
import Theorems.hex_c8.hex_0e.Thm_Formalism_IndefR_Links_hMod_of_herm
import Theorems.hex_76.hex_04.Thm_Formalism_IndefR_Links_hMod_lift
import Theorems.hex_be.hex_db.Thm_Formalism_IndefR_Links_hMod_rep
import Theorems.hex_7f.hex_20.Thm_Formalism_IndefR_Links_measDef_exists
import Theorems.hex_f7.hex_47.Thm_Formalism_IndefR_Links_onb_exists
import Theorems.hex_3e.hex_55.Thm_Formalism_IndefR_Links_RealDat_preliminary_zero_of_model_update
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2b.hex_c5.Thm_Formalism_IndefR_Bridge_ClassPres_card_stab
import Theorems.hex_26.hex_61.Thm_Formalism_IndefR_Bridge_ClassPres_extMem_holds
import Theorems.hex_4b.hex_72.Thm_Formalism_IndefR_Bridge_adInner_ipOn
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le
import Theorems.hex_33.hex_a8.Thm_Formalism_IndefR_PeterssonHilbertSpace_isHermPos_mult
import Theorems.hex_1c.hex_1a.Thm_Formalism_IndefR_PeterssonHilbertSpace_isHermPos_scale
import Theorems.hex_fc.hex_6d.Thm_Formalism_L2_Col_GSD_Iso_card_stab
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Links
theorem _root_.solution (hFD : MeasFDExists D) (hLD : MeasLevDefExists D) (hFund : FundDomExists D) (hSp : SpOK D)
    (hLev : LevOK D) (hHC : HCAll D) (hSch : SchurAll D) (hPet : PetAll D) (hSm : SmAll D) (hDim : DimOK D)
    (hAct : ActRep D) (hX : IdemClass A) (Q : RealDat D A Ks → Prop)
    (hQ1 : ∀ R HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV, Q R →
      Q (R.upd1 HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV))
    (R : RealDat D A Ks) (F : Face D A) (h : R.Pre0 F) (hq : Q R)
    (hLift : LiftsExist (Yc D 0) (R.βY 0) (R.dat0 R.triv) ∧ ∀ i, LiftsExist (Wc D i) (R.βW i) (R.datWp i R.triv)) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ Q R' := by

  obtain ⟨ν0, fd0, hν0⟩ := hFD (Yc D 0) (D.sp.Y_sig _) _ (hLev _ (R.βY 0) (R.dat0 R.triv)).1
  choose νW fdW hνW using fun i : Fin D.R.m =>
    hFD (Wc D i) (D.sp.W_sig _) _ (hLev _ (R.βW i) (R.datWp i R.triv)).1
  choose νX fdX hνX using fun t : T =>
    measDef_exists hLD hFund D.sp.X' _ D.sp.X'_sig hSp.2 (hLev _ R.βX (R.datXt t)).1
  choose νV fdV hνV using fun (i : Fin D.R.m) (t : T) =>
    measDef_exists hLD hFund (Vc D i) _ (D.sp.V_sig _) (fun τ => Or.inl (h.vpos i τ)) (hLev _ (R.βV i) (R.datVt i t)).1
  have hY : ∀ (t : T) (j : ℕ), ∃ (μ : Measure (GA D (Yc D j))) (𝓕 : Set (GA D (Yc D j))),
      (j + 1 < D.R.m → IsMeasFD (Yc D j) (lev D.sp.cm (Yc D j).gram (R.βY j) (R.datYt t j R.triv)) μ 𝓕) ∧
      (j = D.R.m - 1 → IsMeasDef (Yc D j) (lev D.sp.cm (Yc D j).gram (R.βY j) (R.datYt t j R.triv)) μ 𝓕) := by
    intro t j
    by_cases hj : j = D.R.m - 1
    · subst hj
      obtain ⟨μ, 𝓕, hμ⟩ := measDef_exists hLD hFund (Yc D (D.R.m - 1)) _ (D.sp.Y_sig _) hSp.1
        (hLev _ (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv)).1
      exact ⟨μ, 𝓕, fun h2 => absurd h2 (by omega), fun _ => hμ⟩
    · obtain ⟨μ, 𝓕, hμ⟩ := hFD (Yc D j) (D.sp.Y_sig _) _ (hLev _ (R.βY j) (R.datYt t j R.triv)).1
      exact ⟨μ, 𝓕, fun _ => hμ, fun h' => absurd h' hj⟩
  choose νY fdY hνY using hY

  have hθ : IsInfFam R.θ := h.inf
  have herm : ∀ {V : HSp D} {S : D.what₂.Tau → SPar} (_ : V.SigOK) (M : DSModel V S) (β : GL (Fin V.rank) (Lev.EAf D))
      (L : LevDat D.host.E ℂ V.rank) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)),
      IsMeasFD V (lev D.sp.cm V.gram β L) μ 𝓕 →
      IsHermPos (Mult R.θ M (levS V β L) (levChi V β L)) (ipM M μ 𝓕) := by
    intro V S hs M β L μ 𝓕 hμ
    exact isHermPos_mult M μ 𝓕 R.θ _ _ hθ (hHC V hs S R.θ M _ _) (hLev V β L).2 (hSch V hs S R.θ M _ _ μ 𝓕)
      hμ.1.1 hμ.2 (hPet V μ 𝓕 hμ.1.1 hμ.2) (hSm V S M)

  obtain ⟨HE, hHE⟩ := hMod_of_herm (hermPos_mono (herm (D.sp.Y_sig _) (R.MY 0) (R.βY 0) (R.dat0 R.triv) ν0 fd0 hν0)
    (goodPart_le R.θ (R.MY 0) _ _ R.e0))
  have hermW : ∀ i σ, IsHermPos (R.Wall i σ) (ipAt (R.MW i σ) (νW i) (fdW i)) := by
    intro i σ
    have e : ipAt (R.MW i σ) (νW i) (fdW i) = fun x y =>
        ((∏ ρ, ((dimK _ _ (kapAt (Wc D i) σ ρ) : ℚ) : ℝ) : ℝ) : ℂ) * ipM (R.MW i σ) (νW i) (fdW i) x y := by
      funext x y; unfold ipAt; push_cast; rfl
    rw [e]
    exact isHermPos_scale (herm (D.sp.W_sig _) (R.MW i σ) (R.βW i) (R.datWp i R.triv) _ _ (hνW i))
      (Finset.prod_pos fun ρ _ => by exact_mod_cast hDim i σ ρ)
  choose HW hHW using fun i σ => hMod_of_herm (hermW i σ)

  have hermX : ∀ t, IsHermPos (Bridge.AdForms (Bridge.ratF D.sp.X') R.cX.coef.ρ (levEnv _ R.βX (R.datXt t)).J
      (levEnv _ R.βX (R.datXt t)).χ) (Bridge.adInner (Bridge.ratF D.sp.X') (levEnv _ R.βX (R.datXt t)).J (R.B.R t).pres.y) := by
    intro t
    exact hermPos_of_ipOn (Bridge.adInner_ipOn (W := R.cX.W) (R.B.R t).pres.reps (fun c => by
      exact ne_of_eq_of_ne ((R.B.R t).pres.card_stab c) (Nat.pos_iff_ne_zero.mp (by apply Formalism.L2.DIV.CSD.wt_pos))))
  have hermV : ∀ i t, IsHermPos (Bridge.AdForms (Bridge.ratF (Vc D i)) (R.cV i).coef.ρ (levEnv _ (R.βV i) (R.datVt i t)).J
      (levEnv _ (R.βV i) (R.datVt i t)).χ)
      (Bridge.adInner (Bridge.ratF (Vc D i)) (levEnv _ (R.βV i) (R.datVt i t)).J (R.B.L i t).pres.y) := by
    intro i t
    exact hermPos_of_ipOn (Bridge.adInner_ipOn (W := (R.cV i).W) (R.B.L i t).pres.reps (fun c => by
      exact ne_of_eq_of_ne ((R.B.L i t).pres.card_stab c) (Nat.pos_iff_ne_zero.mp (by apply Formalism.L2.DIV.CSD.wt_pos))))
  choose HX hHX using fun t => hMod_of_herm (hermX t)
  choose HV hHV using fun i t => hMod_of_herm (hermV i t)
  choose jX hjX using fun t => hMod_lift (hHX t) (R.B.jR t) (fun x => by exact (R.B.R t).pres.extMem_holds x)
  choose jV hjV using fun i t => hMod_lift (hHV i t) (R.B.jL i t) (fun x => by exact (R.B.L i t).pres.extMem_holds x)

  have hActE := hAct (Yc D 0) (R.βY 0) (R.dat0 R.triv) _ R.θ (R.MY 0) hLift.1 (by unfold LevCh.dat0 datY; simp)
  obtain ⟨gE, hgE⟩ := hMod_rep hHE
    (fun g => postOn (R.MY 0) (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)))
    (by
      intro g x hx
      obtain ⟨hxM, hxK⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨hActE.1 _ x hxM, ?_⟩
      have hxK' : postOn (R.MY 0) R.e0 x = x := by
        have := LinearMap.mem_ker.1 hxK
        rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
      have hc := hActE.2.2.2 G R.eG (RealDat.eC (A := A) D.what₂.embLL)
        (fun a b => by simp only [RealDat.eC]; rw [hX a b]) (R.eG g) x hxM
      refine LinearMap.mem_ker.2 ?_
      rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      exact hc.trans (congrArg (fun y => postOn (R.MY 0) (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) y) hxK'))
    (by
      intro x hx
      simp only [map_one]; exact hActE.2.1 x (Submodule.mem_inf.1 hx).1)
    (by
      intro g g' x hx
      simp only [map_mul]; exact hActE.2.2.1 _ _ x (Submodule.mem_inf.1 hx).1)
  have hActW := fun (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) =>
    hAct (Wc D i) (R.βW i) (R.datWp i R.triv) _ R.θ (R.MW i σ) (hLift.2 i) (by unfold LevCh.datWp datY; simp)
  choose gW hgW using fun (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) => hMod_rep (hHW i σ)
    (fun g => postOn (R.MW i σ) (actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g)))
    (fun g x hx => (hActW i σ).1 _ x hx)
    (by
      intro x hx
      simp only [map_one]; exact (hActW i σ).2.1 x hx)
    (by
      intro g g' x hx
      simp only [map_mul]; exact (hActW i σ).2.2.1 _ _ x hx)

  choose BV hBV using fun (i : Fin D.R.m) (τ : D.what₂.Tau) => onb_exists (Vc D i) (D.sp.V_sig _) (h.vpos i) τ
  exact ⟨R.upd1 HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV, ⟨RealDat.preliminary_zero_of_model_update h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ⟨h.inf, h.vpos, h.cX, h.cV, h.prX, hHX, hHV, hHE, hHW, hgE, hgW, hjX, hjV,
      fun t j h2 => (hνY t j).1 h2, fun t => (hνY t _).2 rfl, hν0, hνX, hνV, hνW, hBV, h.order⟩⟩,
    hQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq⟩
end Formalism.IndefR.Links
