-- Prove2me | solution 1 for GlobalTheory.PZ.PeriodVector.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:32.842945+00:00
-- url     : https://prove2.me/submissions/8df6240e-4a48-48b7-a74e-e27caa0ebdda

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_HWL_Letters_exists_emb_of_fixed
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F E K B : Type} [Field F] [Field E] [Field K] [CommRing B] [Algebra F E] [Algebra F K] [Algebra E K]
  [IsScalarTower F E K] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
namespace GlobalTheory.PZ.PeriodVector
theorem _root_.solution [FiniteDimensional F E] {W : Type} [AddCommGroup W] [Module K W] (σ : E →ₐ[F] E)
    (hσ : Function.Bijective σ) (hfix : ∀ x, σ x = x → ∃ c : F, algebraMap F E c = x)
    (Φ : W →ₗ[K] W) (hΦ : Function.Injective Φ) (m : E → W →ₗ[K] W)
    (hm : ∀ c w, Φ (m c w) = m (σ c) (Φ w)) (v : W) (hv : v ≠ 0) (hc : ∀ c, m c v = algebraMap E K c • v)
    (π : K) (hπ : (Φ ^ Module.finrank F E) v = π • v) (D : Submodule K W) (hD : ∀ w ∈ D, Φ w ∈ D) (hvD : v ∈ D) :
    ∃ e ∈ D, (Φ ^ Module.finrank F E) e = π • e ∧
      Module.finrank K ↥(Submodule.span K (Set.range fun c => m c e)) = Module.finrank F E := by
  classical
  obtain ⟨emb, hbij, hemb⟩ := GlobalTheory.HWL.Letters.exists_emb_of_fixed σ hσ hfix (IsScalarTower.toAlgHom F E K)
  haveI : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨i₀, hi₀⟩ := hbij.2 (IsScalarTower.toAlgHom F E K)
  have heig : ∀ (j : ℕ) (c : E), m c ((Φ ^ j) v) = emb (i₀ + j) c • (Φ ^ j) v := by
    intro j
    induction j with
    | zero => intro c; simp [hi₀, hc]
    | succ j ih =>
      intro c
      obtain ⟨c, rfl⟩ := hσ.2 c
      rw [pow_succ', Module.End.mul_apply, ← hm, ih, map_smul, ← hemb (i₀ + j), Nat.cast_succ, add_assoc]
      rfl
  let w : ZMod (Module.finrank F E) → W := fun i => (Φ ^ i.val) v
  let τ : ZMod (Module.finrank F E) → E → K := fun i => emb (i₀ + i)
  have hw : ∀ i c, m c (w i) = τ i c • w i := fun i c => by
    simp only [w, τ, heig, ZMod.natCast_val, ZMod.cast_id', id]
  have hw0 : ∀ i, w i ≠ 0 := fun i h =>
    hv ((Module.End.iterate_injective hΦ i.val) (h.trans (map_zero _).symm))
  have hτ : LinearIndependent K τ := by
    have h := (linearIndependent_monoidHom E K).comp (fun i => ((emb (i₀ + i) : E →+* K) : E →* K))
      fun i j h => add_left_cancel (hbij.1 (AlgHom.ext fun x => DFunLike.congr_fun h x))
    exact h
  have hspan := span_flip_eq_top_iff_linearIndependent.2 hτ
  have hli : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h1 : ∀ x : ZMod (Module.finrank F E) → K, Fintype.linearCombination K (fun i => a i • w i) x = 0 := by
      intro x
      have hx : x ∈ Submodule.span K (Set.range (flip τ)) := hspan ▸ Submodule.mem_top
      refine (Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination K fun i => a i • w i))).2 ?_ hx
      rintro _ ⟨c, rfl⟩
      have := congrArg (m c) ha
      simp only [map_sum, map_smul, hw, map_zero] at this
      change ∑ i, τ i c • a i • w i = 0
      simpa only [smul_comm (a _)] using this
    have h2 := h1 (Pi.single i 1)
    rw [Fintype.linearCombination_apply_single, one_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_right (hw0 i)
  refine ⟨∑ i, w i, D.sum_mem fun i _ => ?_, ?_, ?_⟩
  · exact Module.End.pow_apply_mem_of_forall_mem _ hD v hvD
  · rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hπ, map_smul]
  · have h1 : (fun c => m c (∑ i, w i)) = Fintype.linearCombination K w ∘ flip τ := by
      funext c
      simp only [map_sum, hw]
      rfl
    rw [h1, Set.range_comp, Submodule.span_image, hspan, Submodule.map_top,
      LinearMap.finrank_range_of_inj hli.fintypeLinearCombination_injective]
    simp
end GlobalTheory.PZ.PeriodVector
