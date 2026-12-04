-- Prove2me | solution 1 for GlobalTheory.DRFil.graded_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:13:08.375801+00:00
-- url     : https://prove2.me/submissions/d54c767f-e320-496e-bf75-d26d3ac5ab8f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CLTateInvariantsFiniteExtensionMem
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriodsStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_DRFil_fil_iff
import Theorems.hex_d5.hex_18.Thm_GlobalTheory_DRFil_alg_mem_fil_zero
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_DRFil_isUnit_cyclotomicPeriod_deRham
import Theorems.hex_d4.hex_d8.Thm_GlobalTheory_DRFil_fil_shift
import Theorems.hex_5e.hex_79.Thm_GlobalTheory_DRFil_theta_sub_iff
import Theorems.hex_e6.hex_74.Thm_GlobalTheory_DRFil_theta_mul
import Theorems.hex_42.hex_68.Thm_GlobalTheory_DRFil_theta_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MemLoc_invariants_finExt
import Theorems.hex_71.hex_d5.Thm_GlobalTheory_MemLoc_locAinf_actC
import Theorems.hex_16.hex_0d.Thm_GlobalTheory_MemLoc_tate_twist_invariants
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_bb.hex_77.Thm_Reformulated_AutPerF_Bcris_isUnit_cyclotomicPeriod_deRham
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
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.DRFil
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.DRFil
theorem _root_.solution (TT : LocTied l P AI) (Θ : MainNotions.LocalSituation.ThetaL P AI) (K : FinExt l) (n : ℤ)
    (e : P.R.BdR) (he : e ∈ (P.PD K).Fil n)
    (hg : ∀ g, (P.PD K).actdR g e - e ∈ (P.PD K).Fil (n + 1)) :
    ∃ κ ∈ (P.PD K).Fil 0, (∀ g, (P.PD K).actdR g κ = κ) ∧ (n ≠ 0 → κ = 0) ∧
      e - κ ∈ (P.PD K).Fil (n + 1) := by
  have hact : ∀ (g : ↥(GK K)) (x : P.R.BdR), x ∈ (P.PD K).Fil 0 →
      Θ.θ ((P.PD K).actdR g x) = Per.σC (g : GQ l) (Θ.θ x) := fun g x hx => by
    rw [P.PD_actdR, Θ.θ_act _ _ ((fil_iff _ _ _ _).1 hx), GlobalTheory.MemLoc.locAinf_actC]
  by_cases hn : n = 0
  · subst hn
    rw [zero_add] at hg ⊢
    obtain ⟨y, hy, ey⟩ := GlobalTheory.MemLoc.invariants_finExt l K (Θ.θ e) (fun g hg' => by
      rw [← hact ⟨g, hg'⟩ e he]
      exact (theta_sub_iff Θ K ((P.PD K).Fil_G _ _ _ he) he).1 (hg _))
    refine ⟨algebraMap ↥K.1 P.R.BdR ⟨y, hy⟩, alg_mem_fil_zero K _, fun g => AlgEquiv.commutes _ _,
      fun h => (h rfl).elim, ?_⟩
    rw [theta_sub_iff Θ K he (alg_mem_fil_zero K _), ← ey]
    exact (Θ.θ_Om y).symm
  · refine ⟨0, Submodule.zero_mem _, fun g => map_zero _, fun _ => rfl, ?_⟩
    obtain ⟨C, hC⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI TT
    obtain ⟨T, hT⟩ := isUnit_cyclotomicPeriod_deRham (P := P) K
    obtain ⟨u, rfl⟩ : ∃ u, e = ((T ^ n : P.R.BdRˣ) : P.R.BdR) * u :=
      ⟨((T ^ n)⁻¹ : P.R.BdRˣ) * e, by rw [Units.mul_inv_cancel_left]⟩
    have hu : u ∈ (P.PD K).Fil 0 := by
      rw [fil_shift Θ K T hT n, zero_add]
      exact he
    rw [sub_zero, add_comm, ← fil_shift Θ K T hT n, ← sub_zero u,
      theta_sub_iff Θ K hu (Submodule.zero_mem _), theta_zero]
    refine GlobalTheory.MemLoc.tate_twist_invariants l C K n _ hn fun g hg' => ?_
    let g' : ↥(GK K) := ⟨g, hg'⟩
    let χ : ℚ_[l]ˣ := (P.PD K).χ g'
    have h1 : Units.map ((P.PD K).actdR g' : P.R.BdR →* P.R.BdR) T =
        Units.map (algebraMap ℚ_[l] P.R.BdR : ℚ_[l] →* P.R.BdR) χ * T := by
      ext
      have h2 := (P.PD K).ι_comm g' (P.PD K).t
      rw [(P.PD K).t_act, P.PD_ι, P.PD_ι, P.period_datum_t_eq, map_smul, ← hT, Algebra.smul_def] at h2
      exact h2.symm
    have h2 : (P.PD K).actdR g' ((T ^ n : P.R.BdRˣ) : P.R.BdR) =
        ((T ^ n : P.R.BdRˣ) : P.R.BdR) * algebraMap ℚ_[l] P.R.BdR ((χ : ℚ_[l]) ^ n) := by
      have h3 := congrArg (fun x : P.R.BdRˣ => ((x ^ n : P.R.BdRˣ) : P.R.BdR)) h1
      simp only [mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map] at h3
      rw [mul_comm, ← Units.val_zpow_eq_zpow_val]
      exact h3
    have h3 := hg g'
    have h4 : algebraMap ℚ_[l] P.R.BdR ((χ : ℚ_[l]) ^ n) ∈ (P.PD K).Fil 0 := by
      rw [IsScalarTower.algebraMap_apply ℚ_[l] ↥K.1 P.R.BdR]
      exact alg_mem_fil_zero K _
    have h5 := (P.PD K).Fil_G g' _ _ hu
    have h6 := (P.PD K).Fil_mul _ _ _ _ h4 h5
    rw [add_zero] at h6
    rw [map_mul, h2, mul_assoc, ← mul_sub, add_comm, ← fil_shift Θ K T hT n,
      theta_sub_iff Θ K h6 hu, theta_mul Θ K h4 h5, hact _ _ hu,
      IsScalarTower.algebraMap_apply ℚ_[l] (Om l) P.R.BdR, Θ.θ_Om] at h3
    rw [← hC.χ, ← map_zpow₀, mul_comm]
    refine Eq.trans ?_ h3
    congr 1
    rw [show ((P.χQ g : ℚ_[l]ˣ) : ℚ_[l]) = χ from (P.PD_χ K g').symm]
    exact IsScalarTower.algebraMap_apply ℚ_[l] (Om l) ℂ_[l] _
end GlobalTheory.DRFil
