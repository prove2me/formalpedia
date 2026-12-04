-- Prove2me | solution 1 for UpperTheory.V.Z.J.stepF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:04:43.611301+00:00
-- url     : https://prove2.me/submissions/63b573b4-3a6a-47a5-b26f-bb00139d2e10

import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_4f.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmHom
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_13.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_TwoApply
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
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
import Theorems.hex_2a.hex_18.Thm_UpperTheory_V_Loc_isCrys_isDR_sub_quot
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology UpperTheory.V UpperTheory.V.Loc
namespace UpperTheory.V.Z.J.StepF
section Alg
variable {G E : Type} [Group G] [Field E]
private theorem two_apply (α κ : G →* Eˣ) (b : G → E) (hb : ∀ g h, b (g * h) = α g * b h + b g * κ h)
    (g : G) (x : E × E) : two α κ b hb g x = (α g * x.1 + b g * x.2, κ g * x.2) := rfl
end Alg
section Cr
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
  [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E]
private theorem crOn_map (φ : G →* GQ l) (hφ : IsOpenEmbedding φ)
    {V : Type} [AddCommGroup V] [Module E V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] E V]
    [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul E V]
    {V' : Type} [AddCommGroup V'] [Module E V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] E V']
    [FiniteDimensional ℚ_[l] V'] [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [IsTopologicalAddGroup V']
    [ContinuousConstSMul E V'] (ρ : Representation E G V) (ρ' : Representation E G V')
    (hρ : ReciprocityTheory.Gal.ContAction ρ) (hρ' : ReciprocityTheory.Gal.ContAction ρ') (f : V →ₗ[E] V')
    (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    (Function.Injective f → CrOn φ ρ' H → CrOn φ ρ H) ∧ (Function.Surjective f → CrOn φ ρ H → CrOn φ ρ' H) := by
  have hφH : IsOpenEmbedding (φ.comp H.subtype) := hφ.comp hH.isOpenEmbedding_subtypeVal
  have hc : Continuous fun p : H × V => ((p.1 : G), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc' : Continuous fun p : H × V' => ((p.1 : G), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have key := isCrys_isDR_sub_quot (φ.comp H.subtype) hφH (ρ.comp H.subtype : Representation E H V)
    (ρ'.comp H.subtype : Representation E H V') (hρ.comp hc) (hρ'.comp hc') (f.restrictScalars ℚ_[l])
    (fun g x => hf g x)
  exact ⟨fun h => (key.1 h).1, fun h => (key.2 h).1⟩
omit [IsTopologicalGroup G] in
private theorem cont_two (α κ : G →* Eˣ) (b : G → E) (hb : ∀ g h, b (g * h) = α g * b h + b g * κ h)
    (hα : Continuous fun g => (α g : E)) (hκ : Continuous fun g => (κ g : E)) (hbc : Continuous b) :
    ReciprocityTheory.Gal.ContAction (two α κ b hb) :=
  (((hα.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).add
    ((hbc.comp continuous_fst).mul (continuous_snd.comp continuous_snd))).prodMk
    ((hκ.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
private theorem core (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) (α κ ε : G →* Eˣ) (b : G → E)
    (hb : ∀ g h, b (g * h) = α g * b h + b g * κ h)
    (hα : Continuous fun g => (α g : E)) (hκ : Continuous fun g => (κ g : E)) (hbc : Continuous b)
    (H : Subgroup G) [H.Normal] (hH : IsOpen (H : Set G)) (hcr : CrOn φ (two α κ b hb) H)
    (hε : ∀ g, (α g : E) = ε g * κ g) :
    (fun g => b g * (((κ g)⁻¹ : Eˣ) : E)) ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep ε) := by
  have c2 := cont_two α κ b hb hα hκ hbc
  have cα : ReciprocityTheory.Gal.ContAction (chRep α) := (hα.comp continuous_fst).mul continuous_snd
  have cκ : ReciprocityTheory.Gal.ContAction (chRep κ) := (hκ.comp continuous_fst).mul continuous_snd
  have e1 : ∀ g x, LinearMap.inl E E E (chRep α g x) = two α κ b hb g (LinearMap.inl E E E x) := by
    intro g x
    simp [two_apply, chRep]
  have e2 : ∀ g x, LinearMap.snd E E E (two α κ b hb g x) = chRep κ g (LinearMap.snd E E E x) := by
    intro g x
    simp [two_apply, chRep]
  have h1 := (crOn_map φ hφ _ _ cα c2 _ e1 H hH).1 LinearMap.inl_injective hcr
  have h2 := (crOn_map φ hφ _ _ c2 cκ _ e2 H hH).2 LinearMap.snd_surjective hcr
  have key := (crExt φ hφ (chRep α) (two α κ b hb) cα c2 κ (LinearMap.inl E E E) (LinearMap.snd E E E) (0, 1)
    (fun g => b g * (((κ g)⁻¹ : Eˣ) : E)) LinearMap.inl_injective Function.Exact.inl_snd rfl e1
    (fun g => by
      ext <;> simp [two_apply]
      field_simp) H hH h1 h2).1 hcr
  have e3 : twist κ⁻¹ (chRep α) = chRep ε := by
    refine MonoidHom.ext fun g => LinearMap.ext fun x => ?_
    change (((κ g)⁻¹ : Eˣ) : E) * ((α g : E) * x) = (ε g : E) * x
    rw [hε, mul_comm (ε g : E), mul_assoc, Units.inv_mul_cancel_left]
  rwa [e3] at key
end Cr
end UpperTheory.V.Z.J.StepF
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology UpperTheory.V UpperTheory.V.Loc
open UpperTheory.V.Z.J.StepF
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l), IsOpenEmbedding φ → ∀ {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (t : G →* GL (Fin 3) E), Continuous (fun g => (t g : Matrix (Fin 3) (Fin 3) E)) → (∀ g i j, j < i → (t g : Matrix (Fin 3) (Fin 3) E) i j = 0) → ∀ (H : Subgroup G) [H.Normal], IsOpen (H : Set G) → CrOn φ (colRep t) H → ∀ i : Fin 2, (∀ g, (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.castSucc = (cycA l l E (φ g) : E) * (t g : Matrix (Fin 3) (Fin 3) E) i.succ i.succ) → (fun g => (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ * ((t g)⁻¹ : GL (Fin 3) E) i.succ i.succ) ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep ((cycA l l E).comp φ)) := by
  intro l _ G _ _ _ φ hφ E _ _ _ _ _ _ _ _ t htc ht H _ hH hcr i hi
  have h10 := fun g => ht g 1 0 (by decide)
  have h20 := fun g => ht g 2 0 (by decide)
  have h21 := fun g => ht g 2 1 (by decide)
  have ce : ∀ a b, Continuous fun g => (t g : Matrix (Fin 3) (Fin 3) E) a b :=
    fun a b => htc.matrix_elem a b
  have cc : ReciprocityTheory.Gal.ContAction (colRep t) :=
    (htc.comp continuous_fst).matrix_mulVec continuous_snd
  have hd : ∀ j g, ((diag t ht j g : Eˣ) : E) = (t g : Matrix (Fin 3) (Fin 3) E) j j := fun j g => rfl
  have hb : ∀ g h, (t (g * h) : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ =
      (diag t ht i.castSucc g : E) * (t h : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ +
      (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ * (diag t ht i.succ h : E) := by
    intro g h
    rw [mul_entry, hd, hd]
    fin_cases i <;> simp [h10, h20, h21]
  have c2 := cont_two _ _ _ hb (ce _ _) (ce _ _) (ce _ _)
  have h2 : CrOn φ (two (diag t ht i.castSucc) (diag t ht i.succ)
      (fun g => (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ) hb) H := by
    fin_cases i
    · refine (crOn_map φ hφ _ _ c2 cc
        (LinearMap.coprod (LinearMap.single E (fun _ : Fin 3 => E) 0) (LinearMap.single E (fun _ : Fin 3 => E) 1))
        (fun g x => ?_) H hH).1 (fun x y h => ?_) hcr
      · funext k
        fin_cases k <;> simp [two_apply, hd, colRep, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h21]
      · exact Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
    · refine (crOn_map φ hφ _ _ cc c2
        (LinearMap.prod (LinearMap.proj (R := E) (φ := fun _ : Fin 3 => E) 1) (LinearMap.proj 2))
        (fun g x => ?_) H hH).2 (fun y => ⟨![0, y.1, y.2], rfl⟩) hcr
      ext <;> simp [two_apply, hd, colRep, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h21]
  have key := core φ hφ _ _ ((cycA l l E).comp φ) _ hb (ce _ _) (ce _ _) (ce _ _) H hH h2 hi
  convert key using 3 with g
  rw [← map_inv, ← map_inv, hd]
end UpperTheory.V.Z.J
