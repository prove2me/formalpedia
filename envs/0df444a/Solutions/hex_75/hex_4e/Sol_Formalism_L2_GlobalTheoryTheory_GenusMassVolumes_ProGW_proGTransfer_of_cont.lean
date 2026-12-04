-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.proGTransfer_of_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:01.301091+00:00
-- url     : https://prove2.me/submissions/feea33f3-943b-4aeb-a7f1-9a6e6effbd8d

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_35.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_isProGrp_transfer
import Theorems.hex_7f.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_splitLift_mem
import Theorems.hex_f1.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_splitLift_fst
import Theorems.hex_16.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_continuous_splitLift
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_15.Thm_Formalism_UG_P_split_injective
import Theorems.hex_4a.hex_a3.Thm_Formalism_UG_P_transport_bc_mem
import Theorems.hex_fc.hex_4b.Thm_Formalism_UG_P_transport_symm_comp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (k : ℕ)
    (σ : E →ₐ[F] E) (J : Matrix (Fin k) (Fin k) E) (hJh : IsHerm (σ : E →+* E) J) (hdet : IsUnit J.det)
    (v : HeightOneSpectrum (𝓞 F)) (s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
    (hs : ∀ x, s (sigR σ (v.adicCompletion F) x) = swapR _ (s x))
    (hsc : letI := tensTopL (F := F) (E := E) (v.adicCompletion F); Continuous s)
    (hsic : letI := tensTopL (F := F) (E := E) (v.adicCompletion F); Continuous s.symm)
    (h : GL (Fin k) (v.adicCompletion F)) (P : Subgroup (GL (Fin k) (v.adicCompletion F)))
    (Uw : Subgroup (GL (Fin k) (E ⊗[F] v.adicCompletion F))) (hUw : Uw ≤ UPts σ J (v.adicCompletion F))
    (hiff : ∀ x ∈ UPts σ J (v.adicCompletion F), x ∈ Uw ↔ h⁻¹ * bc ((RingHom.fst _ _).comp s.toRingHom) x * h ∈ P)
    (g : ℕ) (hP : IsProGrp g P) :
    letI := tensTopL (F := F) (E := E) (v.adicCompletion F)
    IsProGrp g Uw := by
  set K := v.adicCompletion F
  letI : TopologicalSpace (E ⊗[F] K) := tensTopL (F := F) (E := E) K
  have hsig : ∀ e : E, sigR σ K (inclE (F := F) K e) = inclE (F := F) K (σ e) := by
    intro e
    simp [sigR, inclE, Algebra.TensorProduct.map_tmul]
  set J1 : Matrix (Fin k) (Fin k) K := (J.map ((s : E ⊗[F] K →+* K × K).comp (inclE (F := F) K))).map Prod.fst
    with hJ1def
  have hJ' : J.map ((s : E ⊗[F] K →+* K × K).comp (inclE (F := F) K)) = splitJ J1 := by
    refine Matrix.ext fun i j => Prod.ext rfl ?_
    change (s (inclE (F := F) K (J i j))).2 = (s (inclE (F := F) K (J j i))).1
    have hh : J i j = σ (J j i) := (congrFun (congrFun hJh i) j).symm
    rw [hh, ← hsig, hs]
    rfl
  have hJ1 : IsUnit J1.det := by
    have e : J1 = (RingHom.mapMatrix ((RingHom.fst K K).comp ((s : E ⊗[F] K →+* K × K).comp
        (inclE (F := F) K)))) J := by
      ext i j; rfl
    rw [e, ← RingHom.map_det]
    exact hdet.map _
  set φ : E ⊗[F] K →+* K := (RingHom.fst K K).comp s.toRingHom with hφdef
  let θ : GL (Fin k) (E ⊗[F] K) →* GL (Fin k) K := (MulAut.conj h⁻¹).toMonoidHom.comp (bc φ)
  have hθ : ∀ x, θ x = h⁻¹ * bc φ x * h := fun x => by simp [θ, MulAut.conj_apply]
  let ψ : GL (Fin k) K → GL (Fin k) (E ⊗[F] K) :=
    fun a => bc (s.symm : K × K →+* E ⊗[F] K) (splitLift J1 hJ1 (h * a * h⁻¹))
  have hss : ∀ z : GL (Fin k) (E ⊗[F] K), bc (s.symm : K × K →+* E ⊗[F] K) (bc (s : E ⊗[F] K →+* K × K) z) = z :=
    fun z => by apply Units.ext; ext i j; simp [bc]
  have hφs : ∀ L : GL (Fin k) (K × K), bc φ (bc (s.symm : K × K →+* E ⊗[F] K) L) = bc (RingHom.fst K K) L :=
    fun L => by apply Units.ext; ext i j; simp [bc, φ]
  have hθψ : ∀ a, θ (ψ a) = a := by
    intro a
    rw [hθ]
    change h⁻¹ * bc φ (bc (s.symm : K × K →+* E ⊗[F] K) (splitLift J1 hJ1 (h * a * h⁻¹))) * h = a
    rw [hφs, splitLift_fst]
    group
  have hψU : ∀ a, ψ a ∈ UPts σ J K := by
    intro a
    have h1 := splitLift_mem J1 hJ1 (h * a * h⁻¹)
    rw [← hJ'] at h1
    have hc : (s.symm : K × K →+* E ⊗[F] K).comp (swapR K) = (sigR σ K).comp (s.symm : K × K →+* E ⊗[F] K) :=
      transport_symm_comp (sigR σ K) (swapR K) s (RingHom.ext hs)
    have h2 := transport_bc_mem (swapR K) (sigR σ K) _ hc _ _ h1
    have hJm : (J.map ((s : E ⊗[F] K →+* K × K).comp (inclE (F := F) K))).map
        (s.symm : K × K →+* E ⊗[F] K) = J.map (inclE (F := F) K) := by
      ext i j; simp
    rw [hJm] at h2
    exact h2
  have hsJ : ∀ y ∈ UPts σ J K, bc (s : E ⊗[F] K →+* K × K) y ∈ UJ (swapR K) (splitJ J1) := by
    intro y hy
    rw [← hJ']
    have := transport_bc_mem (sigR σ K) (swapR K) (s : E ⊗[F] K →+* K × K) (RingHom.ext hs) _ y hy
    rwa [Matrix.map_map] at this
  have hψθ : ∀ x ∈ UPts σ J K, ψ (θ x) = x := by
    intro x hx
    have e1 : bc φ (ψ (θ x)) = bc φ x := by
      have := hθψ (θ x)
      rw [hθ, hθ] at this
      exact mul_left_cancel (mul_right_cancel this)
    have e2 : bc (s : E ⊗[F] K →+* K × K) (ψ (θ x)) = bc (s : E ⊗[F] K →+* K × K) x :=
      split_injective J1 hJ1 _ _ (hsJ _ (hψU _)) (hsJ _ hx) (congrArg Units.val e1)
    have := congrArg (bc (s.symm : K × K →+* E ⊗[F] K)) e2
    rwa [hss, hss] at this
  have hθc : Continuous θ := by
    have hb : Continuous (bc (n := Fin k) φ) :=
      Continuous.units_map _ (continuous_id.matrix_map (continuous_fst.comp hsc))
    have : (θ : GL (Fin k) (E ⊗[F] K) → GL (Fin k) K) = fun x => h⁻¹ * bc φ x * h := funext hθ
    rw [this]; exact (continuous_const.mul hb).mul continuous_const
  have hψc : Continuous ψ := by
    have hb : Continuous (bc (n := Fin k) (s.symm : K × K →+* E ⊗[F] K)) :=
      Continuous.units_map _ (continuous_id.matrix_map hsic)
    exact hb.comp ((continuous_splitLift J1 hJ1).comp ((continuous_const.mul continuous_id).mul continuous_const))
  refine isProGrp_transfer g θ hθc ψ hψc Uw P ?_ ?_ ?_ hP
  · intro x hx; rw [hθ]; exact (hiff x (hUw hx)).1 hx
  · intro p hp
    have hm : ψ p ∈ Uw := (hiff (ψ p) (hψU p)).2 (by rw [← hθ, hθψ]; exact hp)
    exact ⟨hm, hθψ p⟩
  · intro x hx; exact hψθ x (hUw hx)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
