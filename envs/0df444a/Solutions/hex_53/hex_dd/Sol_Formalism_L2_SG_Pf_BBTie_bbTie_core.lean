-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bbTie_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:10.902131+00:00
-- url     : https://prove2.me/submissions/143412e5-0235-4361-8190-0acccddec3df

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_69.hex_3f.Thm_Formalism_L2_SG_Pf_BBTie_latP_mono
import Theorems.hex_ab.hex_42.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanO
import Theorems.hex_80.hex_2f.Thm_Formalism_L2_SG_Pf_BBTie_bt_bbne_iff
import Theorems.hex_2e.hex_c2.Thm_Formalism_L2_SG_Pf_BBTie_bt_glob_iff
import Theorems.hex_09.hex_d8.Thm_Formalism_L2_SG_Pf_BBTie_bt_g_mem_iff
import Theorems.hex_ff.hex_39.Thm_Formalism_L2_SG_Pf_BBTie_localization_sup_of_le
import Theorems.hex_19.hex_9e.Thm_Formalism_L2_SG_Pf_BBTie_bt_Mplus_le_locP
import Theorems.hex_73.hex_70.Thm_Formalism_L2_SG_Pf_BBTie_bt_fg_le
import Theorems.hex_a6.hex_38.Thm_Formalism_L2_SG_Pf_BBTie_bt_Mplus_fg
import Theorems.hex_52.hex_87.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanO_ff
import Theorems.hex_28.hex_24.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_frFac
import Theorems.hex_07.hex_43.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_O
import Theorems.hex_47.hex_a8.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_Ep
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
set_option maxHeartbeats 1600000
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hE : LocEqC D Z) (hS : LocSatC D Z) (hD : LocDiffC D Z) : BBTie D Z := by
  intro u u' F0 Λ F' hR hPD hMI p
  have hFix := hR.2.1
  have hΛfg : Λ.FG := hFix.1.fg
  have hLift : IsLift Λ (lf D F0) := hFix.2.2.1
  have hFC : IsFixedConv Λ (gS D) (lf D F0) := hFix.2.2.2
  have hXL : XLam Λ (lf D F0) = XS D F0 := hR.2.2
  have hLift' : IsLift Λ F' := hPD.1
  have hadm : IsAdmissible Λ (gS D) (lf D F0) F' := hPD.2.1
  have hXL' : XLam Λ F' = XS D F'.fl := hPD.2.2.2
  have hξ : AdmWit Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F') := by
    unfold admXi; rw [dif_pos hadm]; exact hadm.choose_spec
  have hUUle : UU Λ (lf D F0) F' ≤ Λ := by
    refine sup_le (sup_le (sup_le inf_le_left ?_) inf_le_left) ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hLift.1
    · rw [Submodule.span_le, Set.singleton_subset_iff, hLift'.2]; exact hLift'.1
  have hUUfg := bt_fg_le hΛfg hUUle
  have hBfg : (BLat Λ (lf D F0) F').FG := bt_fg_le hΛfg inf_le_left
  have hff := bt_spanO_ff Z hD p F0 Λ F' hXL hXL' hLift'.2 (Tu D u) (Tu D u')
  have hagree := (Z.agree p).2.2.2.2.2
  unfold locBBne
  set t := locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u') with ht
  have hEff : Submodule.span (D.s.atP p).Ep (Set.range t.f ∪ Set.range t.f') =
      Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (UUE Λ (lf D F0) F' : Set (VS D).V)) := by
    rw [← bt_spanEp_spanO Z p (Set.range t.f ∪ Set.range t.f'), hff, lattice₂, bt_spanEp_spanO Z p, UUE, spanE,
      bt_spanEp_spanE]
  rcases hs : (D.s.atP p).split with _ | sg
  ·
    have hMs : (Z.M p).split = none := by
      rcases hM : (Z.M p).split with _ | g'
      · rfl
      · rw [hM, hs] at hagree; exact hagree.elim
    have hnot : Loc.resChar p ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by
      rw [← D.s_split p, hs]; simp
    have hgP : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
        P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal → (gS D : 𝓞 D.host.E) ∉ P.asIdeal :=
      fun P hP => by rw [bt_g_mem_iff p P hP]; exact hnot
    have hglob : BBneF D Λ (lf D F0) F' p ↔ ∃ P : HeightOneSpectrum (𝓞 D.host.E),
        P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal ∧
        (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ (lf D F0) F') ≠
          Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UU Λ (lf D F0) F')) := by
      constructor
      · rintro ⟨P, hP, -, h2⟩; exact ⟨P, hP, h2 (hgP P hP)⟩
      · rintro ⟨P, hP, h⟩; exact ⟨P, hP, fun hg => absurd hg (hgP P hP), fun _ => h⟩
    rw [hglob, bt_glob_iff Z p hE _ _ hBfg hUUfg]
    have hMM : (locH Z p).MMfam t = Sum.elim t.f t.f' := by
      simp only [Loc.HermSp.MMfam, hMs]
    have hO : Submodule.span (Z.M p).L.O (Set.range ((locH Z p).MMfam t)) = lattice₂ D Z.M p (UU Λ (lf D F0) F') := by
      rw [hMM, Set.Sum.elim_range]; exact hff
    have hEp : Submodule.span (D.s.atP p).Ep (Set.range ((locH Z p).MMfam t)) =
        Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (UUE Λ (lf D F0) F' : Set (VS D).V)) := by
      rw [hMM, Set.Sum.elim_range]; exact hEff
    exact (bt_bbne_iff Z p hS t Λ (UU Λ (lf D F0) F') (UUE Λ (lf D F0) F') hΛfg rfl hO hEp
      (latP_mono Z p hUUle)).symm
  ·
    obtain ⟨g', hMs, hgq⟩ : ∃ g', (Z.M p).split = some g' ∧ g'.q = sg.q := by
      rcases hM : (Z.M p).split with _ | g'
      · rw [hM, hs] at hagree; exact hagree.elim
      · rw [hM, hs] at hagree; exact ⟨g', rfl, hagree.2⟩
    have hin : Loc.resChar p ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by rw [← D.s_split p, hs]; rfl
    have hgP : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
        P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal → (gS D : 𝓞 D.host.E) ∈ P.asIdeal :=
      fun P hP => (bt_g_mem_iff p P hP).2 hin
    have hXfg : (XLam Λ (lf D F0)).FG := bt_fg_le hΛfg inf_le_left
    have hMfg : (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')).FG := bt_Mplus_fg _ hXfg
    have hglob : BBneF D Λ (lf D F0) F' p ↔ ∃ P : HeightOneSpectrum (𝓞 D.host.E),
        P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal ∧
        (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (BLat Λ (lf D F0) F') ≠
          Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F'))) := by
      constructor
      · rintro ⟨P, hP, h1, -⟩; exact ⟨P, hP, h1 (hgP P hP) _ hξ⟩
      · rintro ⟨P, hP, h⟩
        refine ⟨P, hP, fun hg ξ' hξ' heq => h ?_, fun hng => absurd (hgP P hP) hng⟩
        rw [heq]; exact hMI hLift hFC P hg ξ' _ hξ' hξ
    rw [hglob, bt_glob_iff Z p hE _ _ hBfg hMfg]
    have hgS0 : gS D ≠ 0 := by simp [gS, (D.host.g_prime 0).ne_zero, (D.host.g_prime 1).ne_zero]
    have hMΛ : lattice₂ D Z.M p (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')) ≤ lattice₂ D Z.M p Λ := by
      have hsup : lattice₂ D Z.M p (Λ ⊔ Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')) = lattice₂ D Z.M p Λ := by
        refine (hE p _ _ (hΛfg.sup hMfg) hΛfg).2 ?_
        intro P hP
        have := P.isPrime
        exact localization_sup_of_le P.asIdeal (bt_Mplus_le_locP hgS0 Λ (lf D F0) F' hLift _ hξ P (hgP P hP))
      exact (latP_mono Z p le_sup_right).trans hsup.le
    have hφ := bt_typed_frFac Z hE hD p F0 Λ hΛfg hXL hFC hgP
    have hMM : (locH Z p).MMfam t = Sum.elim t.f
        (fun a => algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((sg.q : (D.s.atP p).Fp)⁻¹) • (t.f' a - t.f a)) := by
      simp only [Loc.HermSp.MMfam, hMs, hgq]
    have hO : Submodule.span (Z.M p).L.O (Set.range ((locH Z p).MMfam t)) =
        lattice₂ D Z.M p (Mplus Λ (gS D) (lf D F0) F' (admXi D Λ (lf D F0) F')) := by
      rw [hMM, Set.Sum.elim_range]
      exact bt_typed_O Z hD p F0 Λ F' (Tu D u) (Tu D u') hXL sg hs hφ
    have hq0 : (sg.q : (D.s.atP p).Fp) ≠ 0 := by
      intro h; exact sg.q_irr.ne_zero (Subtype.ext h)
    have hEp : Submodule.span (D.s.atP p).Ep (Set.range ((locH Z p).MMfam t)) =
        Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (UUE Λ (lf D F0) F' : Set (VS D).V)) := by
      rw [hMM, Set.Sum.elim_range]
      exact (bt_typed_Ep Z p F0 Λ F' (Tu D u) (Tu D u') _ hq0).trans hEff
    exact (bt_bbne_iff Z p hS t Λ _ (UUE Λ (lf D F0) F') hΛfg rfl hO hEp hMΛ).symm
end Formalism.L2.SG.Pf.BBTie
