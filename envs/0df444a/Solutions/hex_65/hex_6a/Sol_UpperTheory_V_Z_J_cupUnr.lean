-- Prove2me | solution 1 for UpperTheory.V.Z.J.cupUnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:36.963421+00:00
-- url     : https://prove2.me/submissions/5d04c6fe-0490-4aec-a609-ea7fe4d6b98a

import Definitions.hex_76.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CocycleTransportH1fSurjective
import Definitions.hex_26.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrField
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_d0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsIntBasis
import Definitions.hex_5a.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharFil
import Definitions.hex_d7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobFree
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobCyc
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_9b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CupUnr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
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
import Theorems.hex_69.hex_41.Thm_UpperTheory_V_Loc_charFil
import Theorems.hex_c8.hex_26.Thm_UpperTheory_V_Loc_cycFacts
import Theorems.hex_08.hex_ed.Thm_UpperTheory_V_Loc_frobCyc
import Theorems.hex_04.hex_32.Thm_UpperTheory_V_Loc_frobFree
import Theorems.hex_10.hex_2a.Thm_UpperTheory_V_Loc_isCrField
import Theorems.hex_5a.hex_aa.Thm_UpperTheory_V_Loc_isCrIff
import Theorems.hex_d5.hex_5b.Thm_UpperTheory_V_Loc_openField
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP
import Theorems.hex_56.hex_dd.Thm_UpperTheory_V_Loc_z1fUnr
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
open TensorProduct Module
private theorem exists_deg (l : ℕ) [Fact l.Prime] :
    ∃ (d : GQ l → ℚ_[l]) (σ : GQ l), Continuous d ∧ (∀ s s', d (s * s') = d s + d s') ∧
      (∀ s ∈ Iq l, d s = 0) ∧ ∀ n : ℕ, 0 < n → d (σ ^ n) ≠ 0 := by
  obtain ⟨σ, hσ, -⟩ := frobCyc l
  obtain ⟨f, hf, hI, h1⟩ := frobFree σ hσ (Multiplicative ℤ_[l]) (Multiplicative.ofAdd 1)
  refine ⟨fun s => ((Multiplicative.toAdd (f s) : ℤ_[l]) : ℚ_[l]), σ, ?_, fun s s' => by simp, fun s hs => ?_,
    fun n hn => ?_⟩
  · exact continuous_subtype_val.comp (continuous_toAdd.comp hf)
  · simp [hI s hs]
  · simp [h1, hn.ne']
section
variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
omit [FiniteDimensional ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] in
private theorem cyc_val (K : FinExt l) (g : ↥(GK K)) :
    (cycA l l E (g : GQ l) : E) = algebraMap ℚ_[l] E (cycLL ((PP l).PD K) ℚ_[l] g : ℚ_[l]) := by
  change algebraMap ℤ_[l] E _ = algebraMap ℚ_[l] E (((PP l).PD K).χ g : ℚ_[l])
  rw [(PP l).PD_χ, (cycFacts l l).2.2 g, IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] E]
  rfl
omit [FiniteDimensional ℚ_[l] E] in
private theorem cyc_cont [IsTopologicalRing E] : Continuous fun g : GQ l => (cycA l l E g : E) := by
  have h1 : Continuous (algebraMap ℤ_[l] E) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] E]
    exact (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℚ_[l] E)).comp continuous_subtype_val
  exact h1.comp (Units.continuous_val.comp (cycFacts l l).1)
private theorem gk_case [IsTopologicalRing E] (hP : LocalPublishedTheorems) (K : FinExt l) (κ : ↥(GK K) → E)
    (hκ : κ ∈ UpperTheory.V.Loc.finiteCocycles (GK K).subtype (chRep ((cycA l l E).comp (GK K).subtype)))
    (d : ↥(GK K) → ℚ_[l]) (hd : Continuous d) (hadd : ∀ s s', d (s * s') = d s + d s')
    (hI : ∀ s : ↥(GK K), (s : GQ l) ∈ Iq l → d s = 0) :
    ∃ β : ↥(GK K) → E, Continuous β ∧
      ∀ s s', β (s * s') = β s + (cycA l l E (s : GQ l) : E) * β s' - d s' • κ s := by
  classical
  haveI : ContinuousSMul ℚ_[l] E := IsModuleTopology.toContinuousSMul ℚ_[l] E
  haveI := K.2
  have hφ : IsOpenEmbedding (GK K).subtype :=
    (IntermediateField.fixingSubgroup_isOpen K.1).isOpenEmbedding_subtypeVal
  obtain ⟨T⟩ := tiedP l
  have hc : Continuous fun g : ↥(GK K) => (((cycA l l E).comp (GK K).subtype) g : E) :=
    cyc_cont.comp continuous_subtype_val
  have hdR : IsDR ((PP l).PD K) (resCoef ℚ_[l] (chRep ((cycA l l E).comp (GK K).subtype))) :=
    (isCrIff K _).2.1 (charFil _ hφ _ hc 1 ⟨⊤, isOpen_univ, fun g _ _ => (zpow_one _).symm⟩).1
  have hρ : ∀ g x, resCoef ℚ_[l] (chRep ((cycA l l E).comp (GK K).subtype)) g x =
      (cycLL ((PP l).PD K) ℚ_[l] g : ℚ_[l]) • x := fun g x => by
    rw [Algebra.smul_def, ← cyc_val]
    rfl
  let b := Module.finBasis ℚ_[l] E
  have hdual : IsDual1 ((PP l).PD K) (resCoef ℚ_[l] (chRep ((cycA l l E).comp (GK K).subtype)))
      (1 : Representation ℚ_[l] ↥(GK K) E) b.toDual := by
    refine ⟨fun g x y => ?_, fun x hx => ?_, fun y hy => ?_, rfl⟩
    · rw [hρ]
      simp
    · exact b.toDual_inj x (LinearMap.ext hx)
    · exact b.ext_elem fun i => by rw [← b.toDual_apply_right, hy, map_zero, Finsupp.zero_apply]
  have hκ' : κ ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles ((PP l).PD K) (resCoef ℚ_[l] (chRep ((cycA l l E).comp (GK K).subtype))) := by
    rw [← (isCrField K _).2.2]
    exact hκ
  have hD := ((hP.bk l (PP l) (AIP l) T K).2.1 E E _ 1 b.toDual
    (fun x => hc.mul continuous_const) (fun y => continuous_const) hdR hdual).1 κ hκ'.1
  have hf : ∀ i, ∃ f : ↥(GK K) → ℚ_[l], Continuous f ∧ ∀ s s', f (s * s') =
      f s + (cycLL ((PP l).PD K) ℚ_[l] s : ℚ_[l]) * f s' - d s' * b.repr (κ s) i := by
    intro i
    have hz : (fun s => d s • b i) ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles ((PP l).PD K) (1 : Representation ℚ_[l] ↥(GK K) E) := by
      rw [← (isCrField K _).2.2]
      refine (z1fUnr hP _ hφ (1 : Representation ℚ_[l] ↥(GK K) E) continuous_snd (fun _ _ => rfl) _
        ⟨hd.smul continuous_const, fun s s' => ?_⟩).2 fun s hs => ?_
      · simp [hadd, add_smul]
      · simp [hI s hs]
    obtain ⟨f, hf, h⟩ := hD.1 hκ' _ hz
    refine ⟨f, hf, fun s s' => ?_⟩
    have h1 : (cycLL ((PP l).PD K) ℚ_[l] s : ℚ_[l]) * f s' - f (s * s') + f s =
      b.toDual (κ s) (d s' • b i) := congrFun h (s, s')
    rw [map_smul, b.toDual_apply_left, smul_eq_mul] at h1
    linear_combination -h1
  choose f hf hff using hf
  refine ⟨fun s => ∑ i, f i s • b i, continuous_finset_sum _ fun i _ => (hf i).smul continuous_const,
    fun s s' => ?_⟩
  rw [cyc_val, ← Algebra.smul_def]
  conv_rhs => rw [← b.sum_repr (κ s)]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul,
    ← sub_smul, hff]
end
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology UpperTheory.V UpperTheory.V.Loc
open TensorProduct Module
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l), IsOpenEmbedding φ → ∀ {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E], ∀ κ ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep ((cycA l l E).comp φ)), ∃ u β : G → E, Continuous u ∧ Continuous β ∧ (∀ s s', u (s * s') = u s + u s') ∧ (∀ s, φ s ∈ Iq l → u s = 0) ∧ (∃ s, u s ≠ 0) ∧ ∀ s s', β (s * s') = β s + (cycA l l E (φ s) : E) * β s' - κ s * u s' := by
  intro hP l _ G _ _ _ φ hφ E _ _ _ _ _ _ _ _ κ hκ
  obtain ⟨K, e, he, he', hφe, -, hind, -⟩ := openField φ hφ
  obtain ⟨d, σ, hd, hadd, hI, hσ⟩ := exists_deg l
  have hφ1 : ∀ g, ((e g : ↥(GK K)) : GQ l) = φ g := fun g => DFunLike.congr_fun hφe g
  have hφ' : ∀ g : ↥(GK K), φ (e.symm g) = g := fun g => by rw [← hφ1, e.apply_symm_apply]
  obtain ⟨⟨hκ1, hκ2⟩, x, hx⟩ := hκ
  obtain ⟨β, hβ, hβ'⟩ := gk_case hP K (κ ∘ e.symm) ⟨⟨hκ1.comp he', fun g h => by
      have := hκ2 (e.symm g) (e.symm h)
      rw [← map_mul] at this
      refine this.trans ?_
      change _ + (cycA l l E (φ (e.symm g)) : E) * _ = _
      rw [hφ']
      rfl⟩, x, fun g => by
      refine (hx (e.symm g)).trans ?_
      congr 2
      unfold actC
      rw [hφ']
      congr 1
      refine LinearMap.ext fun y => ?_
      change (cycA l l E (φ (e.symm g)) : E) * _ = _
      rw [hφ']
      rfl⟩ (fun g => d g) (hd.comp continuous_subtype_val) (fun s s' => hadd _ _) (fun s hs => hI _ hs)
  refine ⟨fun s => algebraMap ℚ_[l] E (d (φ s)), β ∘ e,
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap ℚ_[l] E)).comp (hd.comp hφ.continuous),
    hβ.comp he, fun s s' => by simp [hadd], fun s hs => by simp [hI _ hs], ?_, fun s s' => ?_⟩
  · haveI := K.2
    obtain ⟨n, hn, -, s, hs⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := φ.range)
      (by rw [hind]; exact Module.finrank_pos.ne') σ
    exact ⟨s, by simpa [hs] using hσ n hn⟩
  · have := hβ' (e s) (e s')
    simp only [hφ1, Function.comp_apply, MulEquiv.symm_apply_apply, ← map_mul] at this
    rw [Function.comp_apply, this, Algebra.smul_def, mul_comm (κ s)]
    rfl
end UpperTheory.V.Z.J
