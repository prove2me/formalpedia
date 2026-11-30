-- Prove2me | solution 1 for GlobalTheory.Mass.RowPerp.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:47:20.870132+00:00
-- url     : https://prove2.me/submissions/5ff32b0c-41d8-4cea-b440-2cfc0414d451

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_Mass_RowPerp_swap_zero
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_Mass_RowPerp_perp_lattice
import Theorems.hex_e8.hex_53.Thm_Formalism_BasicNotions_baseSpace_posDef
import Theorems.hex_cc.hex_65.Thm_Formalism_BasicNotions_hT_expand
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_64.hex_39.Thm_Formalism_MainNotions_WHyp_Wsp
import Theorems.hex_ed.hex_fe.Thm_Formalism_MainNotions_X_le_orth_Xplus
import Theorems.hex_2d.hex_48.Thm_Formalism_MainNotions_hT_zero_of_mem_Xplus
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_f8.hex_38.Thm_Formalism_UG_P_stdform_sig_pos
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
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowPerp
namespace GlobalTheory.Mass.RowPerp
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word), letI := D.host.cmStar; ∀ F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → (PD (D.sp.X 0).hT ∧ Module.finrank D.host.E (D.sp.X 0).V = D.R.k) ∧ ∀ Λ : Cnt.LatV D, IsRowLat D F0 Λ → IsIntLat (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0)) ∧ Nonempty ((↥(dual (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0))) ⧸ (Lat.L0X D Λ (lf D F0)).comap (dual (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0))).subtype) ≃ₗ[𝓞 D.host.E] (𝓞 D.host.E ⧸ Ideal.span {((Lat.Tu D u : ℕ) : 𝓞 D.host.E)})) := by
  intro D u
  letI := D.host.cmStar
  intro F0 he hz
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  refine ⟨⟨fun τ v hv => ?_, ?_⟩, fun Λ hΛ => ?_⟩
  · have h1 := D.sp.X_sig 0 τ
    rw [baseSpace_posDef D.R D.host.F D.sp τ] at h1
    have h2 := Formalism.UG.P.stdform_sig_pos _ h1 (fun k => τ ((D.sp.X 0).frame.repr v k)) fun e => hv (by
      apply (D.sp.X 0).frame.repr.injective
      refine Finsupp.ext fun k => ?_
      simpa using congrFun e k)
    rw [hT_expand]
    simp only [map_sum, map_mul, D.sp.cm.cmUnram.2.1 τ]
    exact h2
  · rw [(D.sp.X 0).rank_eq, D.sp.X_rank 0 (Nat.zero_le _)]
    simp [Ranks.N]
  have hT : Lat.Tu D u ≠ 0 := fun e => by
    have h1 := D.cOf_eq u
    rw [← D.sp_T, show (D.mem u).A.T = 0 from e, Nat.cast_zero, mul_zero] at h1
    exact D.sp.T_prime.ne_zero (Nat.cast_eq_zero.1 h1.symm)
  obtain ⟨-, ⟨h1, h2, h3, -, h4⟩, -⟩ := hΛ
  have hW := (Formalism.MainNotions.WHyp_Wsp D u hT (lf D F0) he hz).1
  have hs := (D.sp.Y 0).herm
  have hXp : ∀ v, (∀ x ∈ F0.X, (D.sp.Y 0).hT x v = 0) → (D.sp.Y 0).hT F0.z v = 0 →
      v ∈ Lat.orth (D.sp.Y 0) F0.Xplus := fun v a b =>
    (Formalism.MainNotions.mem_orth_iff _ _).2
      (Formalism.MainNotions.hT_zero_of_mem_Xplus F0 (fun i => a _ (Submodule.subset_span ⟨i, rfl⟩)) b)
  have hι : ∀ w, ∀ x ∈ F0.Xplus, (D.sp.Y 0).hT x (D.sp.iXY 0 w) = 0 := fun w =>
    (Formalism.MainNotions.mem_orth_iff _ _).1 (hW.le (Submodule.mem_sup_left ⟨w, rfl⟩))
  have hXX : ∀ y ∈ F0.X, ∀ x ∈ F0.Xplus, (D.sp.Y 0).hT x y = 0 := fun y hy =>
    (Formalism.MainNotions.mem_orth_iff _ _).1 (Formalism.MainNotions.X_le_orth_Xplus F0 hy)
  have hzp : F0.z ∈ F0.Xplus := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsub : ∀ v, (∀ x ∈ F0.X, (D.sp.Y 0).hT x v = 0) →
      (v ∈ Lat.Lsub Λ (lf D F0) ↔ ∃ l ∈ Λ, v - l ∈ F0.X) := fun v hv => by
    constructor
    · rintro ⟨a, -⟩
      obtain ⟨l, hl, x, hx, rfl⟩ := Submodule.mem_sup.1 a
      exact ⟨l, hl.1, by simpa using hx⟩
    · rintro ⟨l, hl, e⟩
      refine ⟨Submodule.mem_sup.2 ⟨l, ⟨hl, (Formalism.MainNotions.mem_orth_iff _ _).2 fun x hx => ?_⟩, v - l, e, by abel⟩,
        (Formalism.MainNotions.mem_orth_iff _ _).2 hv⟩
      have := hXX _ e x (Submodule.mem_sup_left hx)
      rwa [map_sub, hv x hx, zero_sub, neg_eq_zero] at this
  have hXz : ∀ x ∈ F0.X, (D.sp.Y 0).hT x F0.z = 0 := fun x hx => swap_zero hs (hXX x hx _ hzp)
  refine perp_lattice hs (D.sp.Y 0).nondeg (D.sp.X 0).nondeg (D.sp.iXY 0) (D.sp.iXY_isom 0 hm) F0.X F0.z _
    (Nat.cast_ne_zero.2 hT) (by rw [F0.z_norm]; simp) (fun x hx y hy => hXX y hy x (Submodule.mem_sup_left hx)) hXz
    (fun x hx w => hι w x (Submodule.mem_sup_left hx)) (fun w => hι w _ hzp) (fun v a b => ?_) h1 h2 h3.1
    (fun c hc => h4 c ((hsub _ fun x hx => by rw [map_smul, hXz x hx, smul_zero]).2 hc)) _ fun w => ?_
  · obtain ⟨_, ⟨w, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 (hW.ge (hXp v a b))
    exact ⟨w, by simpa using hx⟩
  · rw [← hsub _ fun x hx => hι w x (Submodule.mem_sup_left hx)]
    exact ⟨fun a => a.1, fun a => ⟨a, hι w _ hzp⟩⟩
end GlobalTheory.Mass.RowPerp
