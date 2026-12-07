-- Prove2me | solution 1 for GlobalTheory.BKExp.exponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:15.612592+00:00
-- url     : https://prove2.me/submissions/e933e324-6484-4bbf-821e-5aa7383d0357

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMulStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparison
import Theorems.hex_5e.hex_09.Thm_GlobalTheory_BKExp_jA_apply
import Theorems.hex_0c.hex_27.Thm_GlobalTheory_BKExp_jA_mem
import Theorems.hex_7a.hex_3b.Thm_GlobalTheory_BKExp_frobOW_jA
import Theorems.hex_f5.hex_7c.Thm_GlobalTheory_BKExp_col_mem
import Theorems.hex_dc.hex_a1.Thm_GlobalTheory_BKExp_row_mem
import Theorems.hex_b5.hex_aa.Thm_GlobalTheory_BKExp_iE_pow_mul_mem
import Theorems.hex_48.hex_bd.Thm_GlobalTheory_BKExp_mx_mem
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_BKExp_mxInv_mem
import Theorems.hex_6e.hex_eb.Thm_GlobalTheory_BKExp_mem_range_TWincl
import Theorems.hex_e7.hex_90.Thm_GlobalTheory_BKExp_crd_j
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_BKExp_frob_rowv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_BKReal_PiSys_span_ev_eis
import Theorems.hex_05.hex_9f.Thm_GlobalTheory_BKReal_frobOW_inclO
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_57.hex_42.Thm_GlobalTheory_BK_PhiMod_mxInv_mem
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_BK_PhiMod_mx_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_cb.hex_1f.Thm_GlobalTheory_Prism_Realises_free
import Theorems.hex_0a.hex_f1.Thm_GlobalTheory_T_teichmullerSubOneAinf_properties_compatibleRoots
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKExp
namespace GlobalTheory.BKExp
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod O K l e a ι) (T : LocLat (Gl l) ℚ_[l] K O) (I : Ident t ϖ P T) (α β : ℕ), (∀ m ∈ P.L, E K l e ^ α • m ∈ P.M) → (∀ m ∈ P.M, E K l e ^ β • m ∈ P.L) → ∀ ε δ : OCb l, IsEps ε → δ ^ l = ε → (∀ x, inclO l O (1 ⊗ₜ (muOf δ ^ β)) • I.ofT x ∈ MA P) ∧ (∀ v ∈ MA P, ∃ z : TW (OA l O) T, I.j (inclO l O (1 ⊗ₜ (muOf δ ^ α)) • v) = TWincl (inclO l O) T z) ∧ (∀ x, inclO l O (1 ⊗ₜ (muOf ε ^ β)) • I.ofT x ∈ LA t ϖ P) ∧ ∀ v ∈ LA t ϖ P, ∃ z : TW (OA l O) T, I.j (inclO l O (1 ⊗ₜ (muOf ε ^ α)) • v) = TWincl (inclO l O) T z := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ _ t ϖ ι _ _ P T I α β hα hβ ε δ hε hδ
  obtain ⟨-, h2⟩ := GlobalTheory.T.teichmullerSubOneAinf_properties_compatibleRoots l
  obtain ⟨⟨ξ, hξ, hμ⟩, hφ, -⟩ := h2 ε δ hε hδ
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 ((ϖ.span_ev_eis a).trans hξ.symm)
  have hsplit : ∀ (n : ℕ) (y : OW l O), jA l O (ξ ^ n) * y =
      jA l O ((u : Ainf l) ^ n) * (jA l O (ϖ.ev a (eis l a e)) ^ n * y) := fun n y => by
    rw [← hu, mul_pow, map_mul, map_pow]; ring
  have hX : ∀ i j, jA l O (ξ ^ α) * frobMat t ϖ P i j ∈ (inclO l O).range := fun i j => by
    rw [hsplit]
    exact mul_mem (jA_mem _) (iE_pow_mul_mem t ϖ (fun τ => (P.mat τ : Matrix ι ι (invE l e (A O K))) i j) α
      fun τ => mx_mem P hα τ i j)
  have hXi : ∀ i j, jA l O (ξ ^ β) * frobMatInv t ϖ P i j ∈ (inclO l O).range := fun i j => by
    rw [hsplit]
    exact mul_mem (jA_mem _) (iE_pow_mul_mem t ϖ
      (fun τ => (((P.mat τ)⁻¹ : GL ι (invE l e (A O K))) : Matrix ι ι (invE l e (A O K))) i j) β
      fun τ => mxInv_mem P hβ τ i j)
  have hT : ∀ x i, frobOW l O (I.ofT x i) = (frobMatInv t ϖ P *ᵥ I.ofT x) i := fun x i => by
    have h1 : phiW t ϖ P (I.ofT x) = I.ofT x :=
      mem_Treal.1 (I.range_ofT ▸ LinearMap.mem_range_self I.ofT x)
    rw [phiW_apply] at h1
    conv_rhs => rw [← h1]
    rw [Matrix.mulVec_mulVec, frobMatInv_mul, Matrix.one_mulVec]
  have hc : ∀ x i, jA l O (muOf δ ^ β) * I.ofT x i ∈ (inclO l O).range := fun x =>
    col_mem hμ hφ β _ _ (hT x) hXi
  haveI := T.L.free
  let b := Module.Free.chooseBasis O ↥T.L.T
  have hr : ∀ k i, jA l O (muOf δ ^ α) * rowv b I k i ∈ (inclO l O).range := fun k =>
    row_mem hμ hφ α _ _ (frob_rowv b I k) hX
  refine ⟨fun x => ?_, ?_, fun x => ?_, ?_⟩
  · choose c hc' using hc x
    exact ⟨c, funext fun i => hc' i⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨z, hz⟩ := mem_range_TWincl b (I.j (inclO l O (1 ⊗ₜ (muOf δ ^ α)) • inclV l O ι c)) fun k => by
      rw [crd_j]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      have : (inclO l O (1 ⊗ₜ (muOf δ ^ α)) • inclV l O ι c) i * rowv b I k i =
          inclO l O (c i) * (jA l O (muOf δ ^ α) * rowv b I k i) := by
        change jA l O (muOf δ ^ α) * inclO l O (c i) * _ = _
        ring
      rw [this]
      exact mul_mem (AlgHom.mem_range_self _ _) (hr k i)
    exact ⟨z, hz.symm⟩
  · choose c hc' using hc x
    have hc'' : ∀ i, inclO l O (c i) = jA l O (muOf δ ^ β) * I.ofT x i := hc'
    refine ⟨fun i => frobOA l O (c i), ?_⟩
    have : (fun i => inclO l O (frobOA l O (c i))) =
        jA l O (muOf ε ^ β) • (frobMatInv t ϖ P *ᵥ I.ofT x) := funext fun i => by
      rw [← frobOW_inclO, hc'' i, map_mul, frobOW_jA, map_pow, hφ, hT x i]
      rfl
    rw [inclL_apply, this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, frobMat_mul_inv, Matrix.one_mulVec]
    rfl
  · rintro _ ⟨c, rfl⟩
    obtain ⟨z, hz⟩ := mem_range_TWincl b (I.j (inclO l O (1 ⊗ₜ (muOf ε ^ α)) • inclL t ϖ P c)) fun k => by
      rw [crd_j]
      have e1 : ∑ i, (inclO l O (1 ⊗ₜ (muOf ε ^ α)) • inclL t ϖ P c) i * rowv b I k i =
          ∑ i, frobOW l O (jA l O (muOf δ ^ α) * rowv b I k i) * inclO l O (c i) := by
        simp only [map_mul, frobOW_jA, map_pow, hφ, frob_rowv, inclL_apply, Pi.smul_apply, smul_eq_mul]
        have e2 : ∑ i, (frobMat t ϖ P *ᵥ fun i => inclO l O (c i)) i * rowv b I k i =
            ∑ i, (rowv b I k ᵥ* frobMat t ϖ P) i * inclO l O (c i) := by
          have := Matrix.dotProduct_mulVec (rowv b I k) (frobMat t ϖ P) (fun i => inclO l O (c i))
          simp only [dotProduct] at this
          rw [← this]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        simp only [mul_assoc, ← Finset.mul_sum, e2]
        rw [← map_pow, jA_apply]
      rw [e1]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      obtain ⟨d, hd⟩ := hr k i
      have hd' : inclO l O d = jA l O (muOf δ ^ α) * rowv b I k i := hd
      rw [← hd', frobOW_inclO]
      exact mul_mem (AlgHom.mem_range_self _ _) (AlgHom.mem_range_self _ _)
    exact ⟨z, hz.symm⟩
end GlobalTheory.BKExp
