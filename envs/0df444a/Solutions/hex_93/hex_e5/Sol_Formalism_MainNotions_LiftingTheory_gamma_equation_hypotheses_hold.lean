-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.gamma_equation_hypotheses_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:32.340309+00:00
-- url     : https://prove2.me/submissions/523a5259-5c1a-468a-84f2-ac1e1f029e6b

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682
import Theorems.hex_0f.hex_df.Thm_Formalism_MainNotions_LiftingTheory_first_H_clause_of_uniformizer
import Theorems.hex_8c.hex_d1.Thm_Formalism_MainNotions_LiftingTheory_letter_idempotent_sq
import Theorems.hex_38.hex_5b.Thm_P2M_Formalism_MainNotions_LiftingTheory_idempotent_smul_of_mem_letter__2cf599d09d35
import Theorems.hex_be.hex_99.Thm_Formalism_MainNotions_LiftingTheory_idempotent_mem_invariants
import Theorems.hex_ae.hex_b5.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_constantCoeff_zero
import Theorems.hex_0c.hex_4e.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_smul_injective
import Theorems.hex_02.hex_33.Thm_Formalism_MainNotions_LiftingTheory_invariants_eq_constants_add_uniformizer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hO1 : ∀ y : O, 0 ≤ v (algebraMap O LL y))
    (hO2 : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hO3 : Function.Injective (algebraMap O LL)) (h9 : P9π₀ W) (T : LocLat G Qp LL O)
    (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (hval : coreHval W) (i : ZMod n) {d : ℕ}
    (b : Fin d → W.DD T) (hb : IsFrameΔ W T i b) :
    GammaEquationHypotheses v PD.p W.π₀ (u₁ W) (W.γ T) (NΔi W T i) b where
  hp := PD.hp
  inj := hO3
  v_p := W.v_l
  v_int := hO1
  v_O := hO2
  precomp_injective := uniformizer_smul_injective W h9 T
  P_N := fun x hx => ⟨invariant_smul_mem_invariants' W T _ h9.1 x hx.1, (W.Nl T i).smul_mem _ hx.2⟩
  b_N := hb.1
  dec := by
    intro x hx
    obtain ⟨a, ⟨ha, hxa⟩, -⟩ := hb.2 x hx
    have hsp := fun m => invariants_eq_constants_add_uniformizer W h9 (a m) (ha m).1
    choose a₀ t ht hat using hsp
    refine ⟨fun m => a₀ m i, ∑ m, t m • b m, ?_, ?_⟩
    · exact (NΔi W T i).sum_mem fun m _ =>
        ⟨invariant_smul_mem_invariants' W T _ (ht m) _ (hb.1 m).1, (W.Nl T i).smul_mem _ (hb.1 m).2⟩
    · rw [hxa, h3β, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hE := idempotent_smul_of_mem_letter' W T i (b m) (hb.1 m).2
      have h1 : ((fun j => PowerSeries.C (a₀ m j)) : LetA O n) * letE i =
          algebraMap O (LetA O n) (a₀ m i) * letE i := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [letE]
        · simp [letE, hj]
      have h2 : ((fun j => PowerSeries.C (a₀ m j)) : LetA O n) • b m = a₀ m i • b m := by
        conv_lhs => rw [← hE]
        rw [smul_smul, h1, mul_smul, hE, algebraMap_smul]
      conv_lhs => rw [hat m]
      rw [add_smul, h2, mul_smul]
  uniq := by
    intro y ⟨x', hx', hyx⟩
    obtain ⟨a', ⟨ha', hxa'⟩, -⟩ := hb.2 x' hx'
    have hX : InNΔi W T i (h3β b y) :=
      (NΔi W T i).sum_mem fun m _ => (NΔi W T i).smul_mem _ (hb.1 m)
    have hu := (hb.2 _ hX).unique
      (y₁ := fun m => (letE i : LetA O n) * algebraMap O (LetA O n) (y m))
      (y₂ := fun m => W.π₀ * a' m)
      ⟨fun m => ⟨W.AΔ.mul_mem (idempotent_mem_invariants W i) (W.AΔ.algebraMap_mem _), by
          rw [← mul_assoc, letter_idempotent_sq]⟩, by
        rw [h3β]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, mul_smul, idempotent_smul_of_mem_letter' W T i (b m) (hb.1 m).2, algebraMap_smul]⟩
      ⟨fun m => ⟨W.AΔ.mul_mem h9.1 (ha' m).1, by
          rw [mul_left_comm, (ha' m).2]⟩, by
        rw [hyx, hxa', Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_smul]⟩
    funext m
    have h1 := congrArg PowerSeries.constantCoeff (congrFun (congrFun hu m) i)
    have h2 : ((letE i : LetA O n) * algebraMap O (LetA O n) (y m)) i = PowerSeries.C (y m) := by
      simp [letE]
    have h3 : (W.π₀ * a' m) i = W.π₀ i * a' m i := rfl
    rw [h2, h3, PowerSeries.constantCoeff_C, map_mul, uniformizer_constantCoeff_zero W h9, zero_mul] at h1
    exact h1
  gr := first_H_clause_of_uniformizer W T i h9 hm
  val := hval
end Formalism.MainNotions.LiftingTheory
