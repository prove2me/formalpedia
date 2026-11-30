-- Prove2me | solution 1 for GlobalTheory.isBd_pullback_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:21:35.752147+00:00
-- url     : https://prove2.me/submissions/158a34f4-8606-43a7-8eb9-8a0e5b82ac89

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Theorems.hex_2d.hex_37.Thm_GlobalTheory_ProdSecPot_isPotential_sumPot
import Theorems.hex_26.hex_66.Thm_GlobalTheory_ProdSecPot_isSection_sumPot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_Mean4O_BdSec_bdry_null_chart
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_Mean4O_BdSec_exists_pshOff
import Theorems.hex_89.hex_92.Thm_GlobalTheory_Mean4O_BdSec_mIntegrable
import Theorems.hex_57.hex_1d.Thm_GlobalTheory_Mean4O_BdSec_smoothOn
import Theorems.hex_9b.hex_b4.Thm_GlobalTheory_Mean4O_BdSec_toBot
import Theorems.hex_ec.hex_7c.Thm_GlobalTheory_isSection_pullback_holoMap
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff
noncomputable section
open GlobalTheory
open GlobalTheory.ProdSecPot
namespace GlobalTheory
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ), (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i) ∧ ∀ y, normSec (Λ i) (σ i) y ≤ 1) → ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas n Y) (μ : Y → X), HoloMap B A μ → (∀ i, interior {y | σ i (μ y) (μ y) = 0} = ∅) → ∀ Om : LocPot Y, IsPotential B Om → IsPosPot B Om → GlobalTheory.Mean4O.IsBd B (μ ⁻¹' boundary σ) (fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y)) Om := by
  intro d X _ A m Λ σ hΛ n Y _ _ _ B μ hμ hint Om hO hPos
  let Q : Fin m → LocPot Y := fun i => (Λ i).pullback μ hμ.1
  let τ : Fin m → Y → Y → ℂ := fun i y z => σ i (μ y) (μ z)
  have hQp : ∀ i, IsPotential B (Q i) := fun i => isPotentialPullback A B μ hμ (Λ i) (hΛ i).1
  have hτ : ∀ i, IsSection B (Q i) (τ i) :=
    fun i => isSection_pullback_holoMap d n X Y A B μ hμ (Λ i) (σ i) (hΛ i).2.1
  let L := sumPot Q
  let t : Y → Y → ℂ := fun y z => ∏ i, τ i y z
  have hL : IsPotential B L := isPotential_sumPot B Q hQp
  have hS : IsSection B L t := isSection_sumPot B Q τ hτ
  have hZ : μ ⁻¹' boundary σ = ReciprocityTheory.AnForm.P.bdry t := by
    ext y
    simp [boundary, ReciprocityTheory.AnForm.P.bdry, t, τ, Finset.prod_eq_zero_iff]
  have hle : ∀ i x, logNormSec (Λ i) (σ i) x ≤ 0 := fun i x =>
    Real.log_nonpos (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) ((hΛ i).2.2 x)
  have hr : ∀ y, y ∉ ReciprocityTheory.AnForm.P.bdry t →
      (fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y)) y = ReciprocityTheory.AnForm.P.rW L t y := by
    intro y hy
    have hy' : ∀ i, σ i (μ y) (μ y) ≠ 0 := by
      intro i h
      exact hy (Finset.prod_eq_zero (Finset.mem_univ i) h)
    show _ = Real.exp 1 - 2 * Real.log (‖∏ i, σ i (μ y) (μ y)‖ * Real.exp (-∑ i, (Λ i).φ (μ y) (μ y)))
    rw [norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib,
      Real.log_prod (fun i _ => mul_ne_zero (norm_ne_zero_iff.2 (hy' i)) (Real.exp_pos _).ne')]
    rfl
  have hi : interior (ReciprocityTheory.AnForm.P.bdry t) = ∅ := by
    rw [interior_eq_empty_iff_dense_compl]
    have hc : (ReciprocityTheory.AnForm.P.bdry t)ᶜ = ⋂ i, {y | σ i (μ y) (μ y) = 0}ᶜ := by
      ext y
      simp [ReciprocityTheory.AnForm.P.bdry, t, τ, Finset.prod_eq_zero_iff]
    rw [hc]
    refine dense_iInter_of_isOpen (fun i => ?_) (fun i => ?_)
    · exact (ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.isClosed_bdry (hτ i)).isOpen_compl
    · exact interior_eq_empty_iff_dense_compl.1 (hint i)
  have he : ∀ y, Real.exp 1 ≤ Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (μ y) := fun y => by
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hle i (μ y)
    linarith
  rw [hZ]
  exact ⟨ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.isClosed_bdry hS, GlobalTheory.Mean4O.BdSec.bdry_null_chart hS hi, hO, hPos,
    GlobalTheory.Mean4O.BdSec.smoothOn hL hS hr, fun y _ => he y, GlobalTheory.Mean4O.BdSec.toBot hL hS hr,
    GlobalTheory.Mean4O.BdSec.mIntegrable hL hS hr hi fun _ => hO, GlobalTheory.Mean4O.BdSec.exists_pshOff hO hPos hL hS hr⟩
end GlobalTheory
