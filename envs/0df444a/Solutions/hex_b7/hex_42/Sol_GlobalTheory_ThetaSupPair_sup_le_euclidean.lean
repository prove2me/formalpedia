-- Prove2me | solution 1 for GlobalTheory.ThetaSupPair.sup_le_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:14.131133+00:00
-- url     : https://prove2.me/submissions/1511d6d6-bbcf-4f3a-81cb-4b8c749d4ae1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
import Theorems.hex_80.hex_07.Thm_GlobalTheory_ThetaSupPair_covolume_eq_one
import Theorems.hex_17.hex_b6.Thm_GlobalTheory_ThetaSupPair_real_inner_eq_im
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_8a.Thm_GlobalTheory_ThetaSupBall_sup_le_mean_square
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory
namespace GlobalTheory.ThetaSupPair
theorem _root_.solution (ι : Type) [Fintype ι] (A : AddSubgroup (EuclideanSpace ℂ ι)) (v : ℝ)
    (hv : 1 ≤ v) (hmin : ∀ x ∈ A, x ≠ 0 → 1 / v ≤ ‖x‖ ^ 2)
    (hspan : Submodule.span ℝ (A : Set (EuclideanSpace ℂ ι)) = ⊤)
    (hdual : ∀ x, x ∈ A ↔ ∀ y ∈ A, ∃ m : ℤ, (inner ℂ y x).im = m)
    (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (hper : ∀ x ∈ A, ∀ z, ‖G (z + x)‖ ^ 2 * Real.exp (-Real.pi * ‖z + x‖ ^ 2) =
      ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) :
    (∃ Fd : Set (EuclideanSpace ℂ ι), IsAddFundamentalDomain A Fd volume) ∧
      ∀ Fd : Set (EuclideanSpace ℂ ι), IsAddFundamentalDomain A Fd volume →
      ∀ z, ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) ≤
        3 * (2 * (Fintype.card ι : ℝ) * v + 1) ^ Fintype.card ι *
          ⨍ w in Fd, ‖G w‖ ^ 2 * Real.exp (-Real.pi * ‖w‖ ^ 2) := by
  set L : Submodule ℤ (EuclideanSpace ℂ ι) := AddSubgroup.toIntSubmodule A with hL
  have hv0 : 0 < v := by linarith
  haveI hdA : DiscreteTopology A := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have : ({0} : Set A) = Subtype.val ⁻¹' {x : EuclideanSpace ℂ ι | ‖x‖ ^ 2 < 1 / v} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        simpa using hv0
      · intro hx
        by_contra h0
        exact absurd (hmin x x.2 (fun h => h0 (Subtype.ext h))) (not_le.2 hx)
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).preimage continuous_subtype_val
  haveI : DiscreteTopology L := hdA
  haveI : IsZLattice ℝ L := ⟨hspan⟩
  have hcov : ZLattice.covolume L = 1 := by
    refine covolume_eq_one L (mulI ι) fun y => ?_
    rw [GlobalTheory.mem_dualLattice]
    change _ ↔ mulI ι y ∈ A
    rw [hdual]
    refine forall_congr' fun x => forall_congr' fun _ => exists_congr fun m => ?_
    rw [real_inner_eq_im, eq_comm]
  let b := Module.Free.chooseBasis ℤ L
  have hF0 : IsAddFundamentalDomain A (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) volume :=
    ZLattice.isAddFundamentalDomain b volume
  refine ⟨⟨_, hF0⟩, fun Fd hFd z => ?_⟩
  haveI : Countable A := by
    have : Countable L := Countable.of_equiv _ b.repr.toEquiv.symm
    exact this
  have hvol : volume Fd = 1 := by
    have := ZLattice.covolume_eq_measure_fundamentalDomain L volume (F := Fd) hFd
    rw [hcov] at this
    exact (ENNReal.toReal_eq_one_iff _).1 this.symm
  have hcont : Continuous fun z : EuclideanSpace ℂ ι =>
      ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
    have := hG.continuous
    fun_prop
  have hint : IntegrableOn (fun z : EuclideanSpace ℂ ι =>
      ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) Fd := by
    rw [hFd.integrableOn_iff hF0]
    · exact (hcont.continuousOn.integrableOn_compact
        (ZSpan.fundamentalDomain_isBounded _).isCompact_closure).mono_set subset_closure
    · intro g x
      have := hper g g.2 x
      rw [add_comm] at this
      exact this
  have := GlobalTheory.ThetaSupBall.sup_le_mean_square ι A v Fd G hv hmin hFd hvol hG hper hint z
  rwa [setAverage_eq, Measure.real, hvol, ENNReal.toReal_one, inv_one, one_smul]
end GlobalTheory.ThetaSupPair
