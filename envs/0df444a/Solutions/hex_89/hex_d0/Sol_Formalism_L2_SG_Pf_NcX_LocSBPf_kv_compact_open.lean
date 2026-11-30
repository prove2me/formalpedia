-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.LocSBPf.kv_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:31.87533+00:00
-- url     : https://prove2.me/submissions/346d9d86-cac4-4981-abb5-c901032b92e5

import Mathlib
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_35.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmA
import Definitions.hex_14.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DetAdmC
import Definitions.hex_50.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensFibV
import Definitions.hex_6b.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoGram
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_3e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensPos
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXLocSB
import Theorems.hex_b4.hex_2c.Thm_Formalism_L2_SG_Pf_NcX_LocSBPf_mem_Kf_iff
import Theorems.hex_d2.hex_f1.Thm_Formalism_L2_SG_Pf_NcX_LocSBPf_glue_HA
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_3d.Thm_Formalism_L2_SG_Pf_NcX_AdTupPf_kf_compact_open
import Theorems.hex_12.hex_67.Thm_Formalism_L2_SG_Pf_NcX_KfOrbPf_ev_crd_oev
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_b7.Thm_MassDataMassesW_KCptW_continuous_tensEval
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_32.hex_f0.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_haMap
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_f8.hex_f5.Thm_PI_VolStabW_RestrProdG_t2_tensor_product
import Theorems.hex_93.hex_1c.Thm_PI_VolStabW_locallyCompact_Fv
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
attribute [local simp] PI.UnitaryGroupMassFormula.MeasWCore.Memb.mapV_apply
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.LocSBPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcX.FinVolSk Formalism.L2.SG.Pf.NcX.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable [FiniteDimensional F E]
namespace Formalism.L2.SG.Pf.NcX.LocSBPf
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L)
    (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v) ∧
      IsOpen (Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v) := by
  classical
  let b := Module.finBasis F E
  have : LocallyCompactSpace (Fv F v) := PI.VolStabW.locallyCompact_Fv F v
  have hone : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite,
      ((1 : Matrix (Fin n) (Fin n) (Fv F w ⊗[F] E)) : Fin n → Fin n → Fv F w ⊗[F] E) ∈ latV b w := by
    filter_upwards [ev_crd_oev b] with w hw
    intro i j l
    by_cases h : i = j
    · subst h
      simp only [Matrix.one_apply_eq]
      have h1mem : (1 : Fv F w ⊗[F] E) ∈ OEv (E := E) w := by
        show (1 : Fv F w ⊗[F] E) ∈ Submodule.span (w.adicCompletionIntegers F)
          ((fun x : 𝓞 E => inclR (F := F) (Fv F w) (x : E)) '' Set.univ)
        have : inclR (F := F) (Fv F w) ((1 : 𝓞 E) : E) ∈ Submodule.span (w.adicCompletionIntegers F)
            ((fun x : 𝓞 E => inclR (F := F) (Fv F w) (x : E)) '' Set.univ) :=
          Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_univ _))
        have e1 : inclR (F := F) (Fv F w) ((1 : 𝓞 E) : E) = 1 := by simp [inclR, Algebra.TensorProduct.one_def]
        rwa [e1] at this
      exact hw 1 h1mem l
    · simp only [Matrix.one_apply_ne h]
      exact hw 0 (Submodule.zero_mem _) l
  have hsurj : ∀ g : HA (Fv F v) σ J, ∃ k : HA (Af F) σ J,
      (∀ w, w ≠ v → haMap σ J (evalV F w) k = 1) ∧ haMap σ J (evalV F v) k = g := by
    intro g
    let kv : ∀ w : HeightOneSpectrum (𝓞 F), HA (Fv F w) σ J := Function.update (fun w => 1) v g
    have hev : ∀ᶠ w : HeightOneSpectrum (𝓞 F) in cofinite, kv w = 1 :=
      (Filter.eventually_cofinite_ne v).mono fun w hw => by simp [kv, Function.update_of_ne hw]
    obtain ⟨k, hk⟩ := glue_HA σ J b kv
      (by
        filter_upwards [hev, hone] with w hw h1
        rw [hw]
        show (((1 : GL (Fin n) (Fv F w ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F w ⊗[F] E)) :
          Fin n → Fin n → Fv F w ⊗[F] E) ∈ _
        rw [Units.val_one]; exact h1)
      (by
        filter_upwards [hev, hone] with w hw h1
        rw [hw]
        show ((((1 : GL (Fin n) (Fv F w ⊗[F] E))⁻¹ : GL (Fin n) (Fv F w ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (Fv F w ⊗[F] E)) : Fin n → Fin n → Fv F w ⊗[F] E) ∈ _
        rw [inv_one, Units.val_one]; exact h1)
    refine ⟨k, fun w hw => ?_, ?_⟩
    · rw [hk w]; simp [kv, Function.update_of_ne hw]
    · rw [hk v]; simp [kv]
  have hone_mem : ∀ w, (1 : HA (Fv F w) σ J) ∈ Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) w :=
    fun w => (Kloc (E := E) w (L : Set (Fin n → E))).one_mem
  have himg : Formalism.L2.SG.TypedSets.Kv σ J (L : Set (Fin n → E)) v =
      haMap σ J (evalV F v) '' (Kf σ J (L : Set (Fin n → E)) : Set (HA (Af F) σ J)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨k, hk1, hk2⟩ := hsurj g
      refine ⟨k, (mem_Kf_iff σ J _ k).2 fun w => ?_, hk2⟩
      by_cases hw : w = v
      · subst hw; rw [hk2]; exact hg
      · rw [hk1 w hw]; exact hone_mem w
    · rintro ⟨k, hk, rfl⟩
      exact (mem_Kf_iff σ J _ k).1 hk v
  have hcont : Continuous (haMap σ J (evalV F v)) :=
    PI.UnitaryGroupMassFormula.MeasWCore.continuous_haMap σ J (evalV F v) (MassDataMassesW.KCptW.continuous_tensEval v)
  obtain ⟨hKc, hKo⟩ := Formalism.L2.SG.Pf.NcX.AdTupPf.kf_compact_open σ J L hL
  refine ⟨himg ▸ hKc.image hcont, ?_⟩
  have : SecondCountableTopology (HA (Af F) σ J) :=
    PI.VolStabW.TopoAF.secondCountable_HA_of (Af F) σ J
  have : SigmaCompactSpace (HA (Af F) σ J) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : T2Space (Fv F v ⊗[F] E) := PI.VolStabW.RestrProdG.t2_tensor_product (Fv F v)
  have hopen := MonoidHom.isOpenMap_of_sigmaCompact (haMap σ J (evalV F v))
    (fun g => (hsurj g).elim fun k hk => ⟨k, hk.2⟩) hcont
  rw [himg]
  exact hopen _ hKo
end Formalism.L2.SG.Pf.NcX.LocSBPf
