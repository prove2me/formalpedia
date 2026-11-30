-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcX.KfOrbPf.finite_orbit_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:31.279798+00:00
-- url     : https://prove2.me/submissions/e9c337b2-6afa-46b2-af07-0ffea0c3d944

import Mathlib
import Definitions.hex_bb.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXFinVolSk
import Definitions.hex_00.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXAdTup
import Definitions.hex_7f.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmDecomp
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
import Definitions.hex_57.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_RPGlue
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Theorems.hex_f1.hex_8e.Thm_Formalism_L2_SG_Pf_NcX_KfOrbPf_ev_latLoc_std
import Theorems.hex_04.hex_ae.Thm_Formalism_L2_SG_Pf_NcX_KfOrbPf_entries_oev
import Theorems.hex_12.hex_67.Thm_Formalism_L2_SG_Pf_NcX_KfOrbPf_ev_crd_oev
import Theorems.hex_9e.hex_ba.Thm_Formalism_L2_SG_Pf_NcX_KfOrbPf_projV_eq_map
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_3d.Thm_Formalism_L2_SG_Pf_NcX_AdTupPf_kf_compact_open
import Theorems.hex_1f.hex_55.Thm_Formalism_L2_SG_Pf_NcX_OmDecompPf_projV_ext
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_bd.Thm_PI_UnitaryGroupMassFormula_MeasWCore_Memb_mapV_apply
import Theorems.hex_93.hex_11.Thm_PI_VolStabW_RestrProdG_map_inclR
import Theorems.hex_75.hex_57.Thm_PI_VolStabW_RestrProdG_map_sigR
import Theorems.hex_f8.hex_f5.Thm_PI_VolStabW_RestrProdG_t2_tensor_product
import Theorems.hex_7a.hex_d9.Thm_PI_VolStabW_rpGlue_holds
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.KfOrbPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  MeasureTheory Topology Filter
open Formalism.L2.SG.Pf.NcX.FinVolSk
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcX.KfOrbPf
theorem _root_.solution : KfOrb := by
  intro F E _ _ _ _ _ σ n J a X0 Λ hCM hJ hLat
  classical
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨L, hL, rfl⟩ := hLat
  let b := Module.finBasis F E
  set Y := ratTup (F := F) (Af F) X0 with hYdef
  obtain ⟨hKc, -⟩ := Formalism.L2.SG.Pf.NcX.AdTupPf.kf_compact_open σ J L hL
  have hmat : Continuous (fun g : HA (Af F) σ J =>
      ((HA.mat (Af F) σ J g : GL (Fin n) (Af F ⊗[F] E)) : Matrix (Fin n) (Fin n) (Af F ⊗[F] E))) :=
    Units.continuous_val.comp continuous_subtype_val
  have hact : Continuous (fun g : HA (Af F) σ J => g • Y) := by
    refine continuous_pi fun c => ?_
    show Continuous (fun g : HA (Af F) σ J =>
      ((HA.mat (Af F) σ J g : GL (Fin n) (Af F ⊗[F] E)) : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)).mulVec (Y c))
    exact hmat.matrix_mulVec continuous_const

  have hcomp : ∀ (v : HeightOneSpectrum (𝓞 F)) (g : HA (Af F) σ J),
      projV v (g • Y) = (((HA.mat (Af F) σ J g : GL (Fin n) (Af F ⊗[F] E)) : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)).map
        (tensMap (E := E) (evalV F v))).mulVec ∘ (fun c => ratTup (F := F) (Fv F v) X0 c) := by
    intro v g
    funext c i
    change tensMap (E := E) (evalV F v)
        (((HA.mat (Af F) σ J g : GL (Fin n) (Af F ⊗[F] E)) : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)).mulVec (Y c) i) = _
    rw [RingHom.map_mulVec]
    congr 1
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  ·
    have : T2Space (Af F ⊗[F] E) := PI.VolStabW.RestrProdG.t2_tensor_product (Af F)
    have e : {x : Fin a → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J (L : Set (Fin n → E)), x = k • ratTup (Af F) X0} =
        (fun g : HA (Af F) σ J => g • Y) '' (Kf σ J (L : Set (Fin n → E)) : Set (HA (Af F) σ J)) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    rw [e]
    exact (hKc.image hact).isClosed.measurableSet
  ·
    rintro ⟨k, hk, rfl⟩ v
    refine ⟨haMap σ J (evalV F v) k, ?_, ?_⟩
    · have h1 : k ∈ (Kloc (E := E) v (L : Set (Fin n → E))).comap ((compV v).comp (incAf σ J)) :=
        (Subgroup.mem_iInf.1 hk) v
      exact h1
    · rw [hcomp v k]
      rfl
  ·
    intro hx
    choose kv hkv hxv using hx
    have hgoodV : ∀ᶠ v in cofinite, ∀ g : GL (Fin n) (Fv F v ⊗[F] E),
        g ∈ Kloc (E := E) v (L : Set (Fin n → E)) →
          (g : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) ∈ latV (M := n) (n := n) b v := by
      filter_upwards [ev_latLoc_std L hL, ev_crd_oev b] with v hv hc
      intro g hg i j l
      have hg' : g ∈ Kloc (E := E) v
          ((MassDataMassesW.KCptW.stdSub : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) := by
        intro y; rw [← hv]; exact hg y
      exact hc _ (entries_oev v g hg' i j) l
    let mat : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := fun v =>
      ((HA.mat (Fv F v) σ J (kv v) : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    let imat : ∀ v : HeightOneSpectrum (𝓞 F), Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := fun v =>
      (((HA.mat (Fv F v) σ J (kv v))⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    have hK1 : ∀ v, HA.mat (Fv F v) σ J (kv v) ∈ Kloc (E := E) v (L : Set (Fin n → E)) := hkv
    have hg1 : ∀ᶠ v in cofinite, mat v ∈ latV b v :=
      hgoodV.mono fun v h => h _ (hK1 v)
    have hg2 : ∀ᶠ v in cofinite, imat v ∈ latV b v :=
      hgoodV.mono fun v h => h _ ((Kloc (E := E) v (L : Set (Fin n → E))).inv_mem (hK1 v))
    obtain ⟨Γ, -, hΓ⟩ := PI.VolStabW.rpGlue_holds F E n n _ b
    let A : Matrix (Fin n) (Fin n) (Af F ⊗[F] E) := projFin (Γ (0, mat))
    let A' : Matrix (Fin n) (Fin n) (Af F ⊗[F] E) := projFin (Γ (0, imat))
    have hA : ∀ v, A.map (tensMap (E := E) (evalV F v)) = mat v := (hΓ (0, mat) hg1).2
    have hA' : ∀ v, A'.map (tensMap (E := E) (evalV F v)) = imat v := (hΓ (0, imat) hg2).2
    have hAA' : A * A' = 1 := by
      refine Formalism.L2.SG.Pf.NcX.OmDecompPf.projV_ext b fun v => ?_
      rw [projV_eq_map, projV_eq_map, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hA, hA']
      exact Units.mul_inv (HA.mat (Fv F v) σ J (kv v))
    have hA'A : A' * A = 1 := by
      refine Formalism.L2.SG.Pf.NcX.OmDecompPf.projV_ext b fun v => ?_
      rw [projV_eq_map, projV_eq_map, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hA, hA']
      exact Units.inv_mul (HA.mat (Fv F v) σ J (kv v))
    let gGL : GL (Fin n) (Af F ⊗[F] E) := ⟨A, A', hAA', hA'A⟩
    have hcT : ∀ v (X : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)),
        (Formalism.UG.cT (sigR (Af F) σ) X).map (tensMap (E := E) (evalV F v)) =
          Formalism.UG.cT (sigR (Fv F v) σ) (X.map (tensMap (E := E) (evalV F v))) := by
      intro v X
      ext i j
      simp only [Formalism.UG.cT, Matrix.transpose_apply, Matrix.map_apply]
      exact PI.VolStabW.RestrProdG.map_sigR (evalV F v) σ (X j i)
    have hJR : ∀ v, (JR (Af F) J).map (tensMap (E := E) (evalV F v)) = JR (Fv F v) J := by
      intro v
      ext i j
      exact PI.VolStabW.RestrProdG.map_inclR (evalV F v) (J i j)
    have hmem : gGL ∈ HR (Af F) σ J := by
      show Formalism.UG.cT (sigR (Af F) σ) A * JR (Af F) J * A = JR (Af F) J
      refine Formalism.L2.SG.Pf.NcX.OmDecompPf.projV_ext b fun v => ?_
      rw [projV_eq_map, projV_eq_map, Matrix.map_mul, Matrix.map_mul, hcT, hJR, hA]
      exact (kv v).2
    let k : HA (Af F) σ J := (⟨gGL, hmem⟩ : HR (Af F) σ J)
    refine ⟨k, ?_, ?_⟩
    · refine Subgroup.mem_iInf.2 fun v => ?_
      show ∀ y, y ∈ latLoc (E := E) v (L : Set (Fin n → E)) ↔
        Matrix.mulVec (((compV v (incAf σ J k)) : GL (Fin n) (Fv F v ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) y ∈ latLoc (E := E) v (L : Set (Fin n → E))
      have e : (((compV v (incAf σ J k)) : GL (Fin n) (Fv F v ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = mat v := hA v
      rw [e]
      exact hK1 v
    · refine Formalism.L2.SG.Pf.NcX.OmDecompPf.projV_ext b fun v => ?_
      rw [hxv v, hcomp v k]
      have e : (((HA.mat (Af F) σ J k : GL (Fin n) (Af F ⊗[F] E)) : Matrix (Fin n) (Fin n) (Af F ⊗[F] E)).map
          (tensMap (E := E) (evalV F v))) = mat v := hA v
      rw [e]
      rfl
end Formalism.L2.SG.Pf.NcX.KfOrbPf
