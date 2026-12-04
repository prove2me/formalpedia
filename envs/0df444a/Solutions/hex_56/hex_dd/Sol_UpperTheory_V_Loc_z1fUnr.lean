-- Prove2me | solution 1 for UpperTheory.V.Loc.z1fUnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:50:06.568611+00:00
-- url     : https://prove2.me/submissions/f0efe4e9-7d44-470d-a321-f3664c0df327

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_c9.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MemIK
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_b8.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_WtMatFix
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_b6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDataComparison
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Definitions.hex_d0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsIntBasis
import Theorems.hex_53.hex_dd.Thm_UpperTheory_V_Loc_unrFil
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_84.Thm_GlobalTheory_AdmLoc_extRep_apply
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_MemLoc_TateTwist_decomp
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_86.hex_bd.Thm_UpperTheory_V_Loc_crExt
import Theorems.hex_59.hex_b7.Thm_UpperTheory_V_Loc_crUnr
import Theorems.hex_a6.hex_8b.Thm_UpperTheory_V_Loc_crWt0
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
section Ext
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] (φ : G →* GQ l)
private theorem crOn_top {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ρ : Representation ℚ_[l] G V) :
    CrOn φ ρ ⊤ ↔ IsCr φ ρ := by
  have hs : Function.Surjective (⊤ : Subgroup G).subtype := fun g => ⟨⟨g, trivial⟩, rfl⟩
  have h1 : (φ.comp (⊤ : Subgroup G).subtype).range = φ.range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← MonoidHom.range_eq_map]
  have h2 : Dcr (φ.comp (⊤ : Subgroup G).subtype)
      (resCoef ℚ_[l] (ρ.comp (⊤ : Subgroup G).subtype : Representation ℚ_[l] (⊤ : Subgroup G) V)) =
      Dcr φ (resCoef ℚ_[l] ρ) := by
    unfold Dcr
    exact hs.iInf_congr _ fun g => rfl
  unfold CrOn IsCr
  rw [h1, h2]
private theorem map_mem_FilT {V V' : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup V'] [Module ℚ_[l] V']
    (f : V →ₗ[ℚ_[l]] V') (s : Bdr l →ₗ[ℚ_[l]] Bdr l) (a : ℤ)
    (hs : ∀ b ∈ ((PP l).PD (botExt l)).Fil a, s b ∈ ((PP l).PD (botExt l)).Fil a)
    (y : V ⊗[ℚ_[l]] Bdr l) (hy : y ∈ FilT ℚ_[l] V a) : TensorProduct.map f s y ∈ FilT ℚ_[l] V' a := by
  obtain ⟨x, rfl⟩ := hy
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => exact ⟨f v ⊗ₜ ⟨s b.1, hs _ b.2⟩, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
private theorem act_mem_fil (g : GQ l) (a : ℤ) (b : Bdr l) (hb : b ∈ ((PP l).PD (botExt l)).Fil a) :
    (PP l).actQdR g b ∈ ((PP l).PD (botExt l)).Fil a := by
  have hg : g ∈ GK (botExt l) := by
    change g ∈ (⊥ : IntermediateField ℚ_[l] (Om l)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    trivial
  have := ((PP l).PD (botExt l)).Fil_G ⟨g, hg⟩ a b hb
  rwa [(PP l).PD_actdR] at this
variable {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (ρ : Representation ℚ_[l] G V)
private theorem extRep_apply (c : G → V) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (g : G) (p : V × ℚ_[l]) :
    extRep ρ c hc g p = (ρ g p.1 + p.2 • c g, p.2) := rfl
private theorem fst_act (c : G → V) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (g : G)
    (z : (V × ℚ_[l]) ⊗[ℚ_[l]] Bdr l) :
    TensorProduct.map (LinearMap.fst ℚ_[l] V ℚ_[l]) LinearMap.id (actD φ (extRep ρ c hc) g z) =
      actD φ ρ g (TensorProduct.map (LinearMap.fst ℚ_[l] V ℚ_[l]) LinearMap.id z) +
      TensorProduct.map (LinearMap.toSpanSingleton ℚ_[l] V (c g)) ((PP l).actQdR (φ g)).toLinearMap
        (TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => simp [UpperTheory.V.Loc.actD, extRep_apply, add_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
private theorem snd_act (c : G → V) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (g : G)
    (z : (V × ℚ_[l]) ⊗[ℚ_[l]] Bdr l) :
    TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id (actD φ (extRep ρ c hc) g z) =
      actD φ (1 : Representation ℚ_[l] G ℚ_[l]) g
        (TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => simp [UpperTheory.V.Loc.actD, extRep_apply]
  | add x y hx hy => simp only [map_add, hx, hy]
private theorem decomp (z : (V × ℚ_[l]) ⊗[ℚ_[l]] Bdr l) :
    z = TensorProduct.map (LinearMap.inl ℚ_[l] V ℚ_[l]) LinearMap.id
        (TensorProduct.map (LinearMap.fst ℚ_[l] V ℚ_[l]) LinearMap.id z) +
      TensorProduct.map (LinearMap.inr ℚ_[l] V ℚ_[l]) LinearMap.id
        (TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => simp [← add_tmul]
  | add x y hx hy =>
    simp only [map_add]
    conv_lhs => rw [hx, hy]
    abel
private theorem ext_fil [TopologicalSpace G] [IsTopologicalGroup G] (hφ : IsOpenEmbedding φ)
    [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V]
    (hρ : ContAction ρ) (hI : ∀ g, φ g ∈ Iq l → ρ g = 1)
    (c : G → V) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) :
    FilD φ (extRep ρ c hc) 0 = Ddr φ (extRep ρ c hc) ∧ FilD φ (extRep ρ c hc) 1 = ⊥ := by
  have hinv : ∀ z ∈ Ddr φ (extRep ρ c hc), ∀ g, actD φ (extRep ρ c hc) g z = z := fun z hz g => by
    have := (Submodule.mem_iInf _).1 hz g
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  have h1 := unrFil φ hφ (1 : Representation ℚ_[l] G ℚ_[l]) continuous_snd (fun _ _ => rfl)
  have h2 := unrFil φ hφ ρ hρ hI
  constructor
  · refine inf_eq_left.2 fun z hz => ?_
    have hb := (h1 (TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id z)).1 fun g => by
      rw [← snd_act φ ρ c hc, hinv z hz, sub_self]
      exact Submodule.zero_mem _
    have hy := (h2 (TensorProduct.map (LinearMap.fst ℚ_[l] V ℚ_[l]) LinearMap.id z)).1 fun g => by
      have h3 := fst_act φ ρ c hc g z
      rw [hinv z hz] at h3
      rw [sub_eq_neg_add, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg, sub_eq_of_eq_add' h3]
      exact map_mem_FilT _ _ 0 (act_mem_fil _ 0) _ hb
    rw [decomp z]
    exact Submodule.add_mem _ (map_mem_FilT _ _ 0 (fun _ h => h) _ hy) (map_mem_FilT _ _ 0 (fun _ h => h) _ hb)
  · refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    have hb := (h1 (TensorProduct.map (LinearMap.snd ℚ_[l] V ℚ_[l]) LinearMap.id z)).2
      (fun g => by rw [← snd_act φ ρ c hc, hinv z hz.1]) (map_mem_FilT _ _ 1 (fun _ h => h) _ hz.2)
    have hy := (h2 (TensorProduct.map (LinearMap.fst ℚ_[l] V ℚ_[l]) LinearMap.id z)).2
      (fun g => by
        have h3 := fst_act φ ρ c hc g z
        rw [hinv z hz.1, hb, map_zero, add_zero] at h3
        exact h3.symm) (map_mem_FilT _ _ 1 (fun _ h => h) _ hz.2)
    rw [decomp z, hb, hy, map_zero, map_zero, add_zero]
private theorem rat_case [TopologicalSpace G] [IsTopologicalGroup G] (hφ : IsOpenEmbedding φ)
    [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul ℚ_[l] V] (hρ : ContAction ρ) (hI : ∀ g, φ g ∈ Iq l → ρ g = 1)
    (c : G → V) (hc : c ∈ Z1 ρ) : c ∈ UpperTheory.V.Loc.finiteCocycles φ ρ ↔ ∀ g, φ g ∈ Iq l → c g = 0 := by
  haveI : ContinuousSMul ℚ_[l] V := IsModuleTopology.toContinuousSMul ℚ_[l] V
  have hρ' : ContAction (extRep ρ c hc.2) := by
    have h1 : Continuous fun p : G × (V × ℚ_[l]) => ρ p.1 p.2.1 :=
      Continuous.comp (f := fun p : G × (V × ℚ_[l]) => (p.1, p.2.1)) hρ (by fun_prop)
    have h2 := hc.1
    exact (h1.add ((continuous_snd.comp continuous_snd).smul (h2.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_snd)
  have ht : twist (1 : G →* ℚ_[l]ˣ)⁻¹ ρ = ρ := by
    ext g x
    simp [twist]
  have hch : ∀ g x, chRep (1 : G →* ℚ_[l]ˣ) g x = x := fun g x => by simp [chRep]
  have key := crExt φ hφ ρ (extRep ρ c hc.2) hρ hρ' 1 (LinearMap.inl ℚ_[l] V ℚ_[l]) (LinearMap.snd ℚ_[l] V ℚ_[l])
    (0, 1) c LinearMap.inl_injective Function.Exact.inl_snd rfl (fun g x => by simp [extRep_apply])
    (fun g => by simp [extRep_apply]) ⊤ isOpen_univ
    ((crOn_top φ _).2 (crUnr φ hφ ρ hρ 0 fun g hg x => by simp [hI g hg]))
    ((crOn_top φ _).2 (crUnr φ hφ _ (by
      unfold ReciprocityTheory.Gal.ContAction
      simp only [hch]
      exact continuous_snd) 0 fun g hg x => by simp [hch]))
  rw [ht, crOn_top] at key
  rw [← key]
  constructor
  · intro h g hg
    obtain ⟨h0, h1⟩ := ext_fil φ ρ hφ hρ hI c hc.2
    have := DFunLike.congr_fun (crWt0 φ hφ _ hρ' h h0 h1 g hg) (0, 1)
    simpa [extRep_apply] using this
  · intro h
    exact crUnr φ hφ _ hρ' 0 fun g hg x => by simp [extRep_apply, hI g hg, h g hg]
end Ext
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
namespace UpperTheory.V.Loc
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {A : Type} [CommRing A] [Algebra ℚ_[l] A] {V : Type} [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] (ρ : Representation A G V), ContAction ρ → (∀ g, φ g ∈ Iq l → ρ g = 1) → ∀ c ∈ Z1 ρ, (c ∈ UpperTheory.V.Loc.finiteCocycles φ ρ ↔ ∀ g, φ g ∈ Iq l → c g = 0) := by
  intro _ l _ G _ _ _ φ hφ A _ _ V _ _ _ _ _ _ _ _ _ ρ hρ hI c hc
  haveI : ContinuousSMul ℚ_[l] V := IsModuleTopology.toContinuousSMul ℚ_[l] V
  exact rat_case φ (resCoef ℚ_[l] ρ) hφ hρ
    (fun g hg => LinearMap.ext fun x => DFunLike.congr_fun (hI g hg) x) c hc
end UpperTheory.V.Loc
