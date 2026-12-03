-- Prove2me | solution 1 for UpperTheory.Et.E3.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:02:02.841005+00:00
-- url     : https://prove2.me/submissions/62d96757-4ea7-4211-8c5b-e73b8cbf466d

import Mathlib
import Definitions.hex_7c.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyContinuityFilteredColimitRings
import Definitions.hex_b0.hex_00.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_StrictHenselizationStalkEquivOfColimitPresentati
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SimplicialChainsDegreeZeroInjective
import Definitions.hex_84.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CechLevelIsoSigmaIntersectionsOfCoprod
import Definitions.hex_bd.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension
import Definitions.hex_6f.hex_f9.Def_Development_EtaleCohomology_EtaleSheaves_AICSHPf
import Definitions.hex_de.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_AffinePf
import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_bc.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_BasePf
import Definitions.hex_49.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangePolynomialInductionOfLimit
import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_c1.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_CompositionGoal
import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_24.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_DescIntPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_44.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_DescendPf
import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Definitions.hex_3e.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanComparison
import Definitions.hex_b0.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_KerLocOf
import Definitions.hex_6b.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_EtAffNbhdPf
import Definitions.hex_c8.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_EtAlgPf
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_EtStagePf
import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_27.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_FracAICPf
import Definitions.hex_4e.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf
import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_f3.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
import Definitions.hex_0b.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_HensIntPf
import Definitions.hex_42.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_IECobPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Definitions.hex_ee.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_IntClosPf
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf
import Definitions.hex_ef.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_LocEtPf
import Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Definitions.hex_04.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceDiscrete
import Definitions.hex_3b.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_PointwisePf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
import Definitions.hex_f7.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_PushPf
import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_bf.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_RelEqvInjPf
import Definitions.hex_2c.hex_7a.Def_Development_EtaleCohomology_EtaleSheaves_SHAlgSecPf
import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_24.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_SHLocPf
import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_41.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_SecPrePf
import Definitions.hex_d8.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_SepTensorPf
import Definitions.hex_27.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_SpreadOf
import Definitions.hex_b1.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_StalkCut
import Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
import Definitions.hex_7f.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_TruncationPieces
import Definitions.hex_a9.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_TruncBijPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Definitions.hex_3f.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_TwFBijPf
import Definitions.hex_f2.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_SpSOfIntegralInjective
import Definitions.hex_a0.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_StrictLocalStalks_ULAStalkOf
import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_41.hex_f3.Def_Development_EtaleCohomology_WeilConjectures_AbsorbPf
import Definitions.hex_99.hex_14.Def_Development_EtaleCohomology_WeilConjectures_EtaleNeighborhoodsHaveCommonRefinement
import Definitions.hex_c8.hex_11.Def_Development_EtaleCohomology_WeilConjectures_EtaleAlgebrasHaveSmallModelSet
import Definitions.hex_14.hex_e1.Def_Development_EtaleCohomology_WeilConjectures_EtaleNeighborhoodsEqualizeParallelMaps
import Definitions.hex_ca.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_N81
import Theorems.hex_93.hex_d7.Thm_UpperTheory_Et_E3_n5
import Theorems.hex_eb.hex_63.Thm_UpperTheory_Et_E3_n8
import Theorems.hex_ac.hex_a4.Thm_UpperTheory_Et_E3_n78
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_8d.hex_42.Thm_LateralTheory_EWeil_AbsorbPf_comp_val
import Theorems.hex_b9.hex_6f.Thm_LateralTheory_EWeil_AbsorbPf_id_val
import Theorems.hex_9b.hex_08.Thm_LateralTheory_E_t_E3Cut_Good_of_equiv
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] LateralTheory.EWeil.AbsorbPf.comp_val
attribute [local simp] LateralTheory.EWeil.AbsorbPf.id_val
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open UpperTheory UpperTheory.Et UpperTheory.Et.E3
open CategoryTheory LateralTheory.E.t_E3Cut
namespace UpperTheory.Et.E3
theorem _root_.solution (H : LateralTheory.E.t_E3Cut.Hyp) : GlobalTheory.EtC.E3 := by
  intro q _ T _ _ _ hAIC hq X p _ i
  have hAR : LateralTheory.E.t_E3Cut.AlgRes (CommRingCat.ofHom (algebraMap T (FractionRing T))) := by
    intro Q hQ c
    obtain ⟨⟨a, b⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors T) c
    have hb : algebraMap T (FractionRing T) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨Polynomial.C (b : T) * Polynomial.X - Polynomial.C a, ⟨1, ?_⟩, ?_⟩
    · intro hmem
      apply hQ.ne_top
      apply Ideal.eq_top_of_isUnit_mem _ _ (IsUnit.mk0 _ hb)
      simpa using hmem
    · have h0 : Polynomial.eval₂ (CommRingCat.Hom.hom (CommRingCat.ofHom (algebraMap T (FractionRing T)))) c
          (Polynomial.C (b : T) * Polynomial.X - Polynomial.C a) = 0 := by
        simp only [CommRingCat.hom_ofHom, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X]
        rw [mul_comm, hc, sub_self]
      rw [h0]
      exact Q.zero_mem
  have hgood : ∀ n : ℕ, LateralTheory.E.t_E3Cut.Good q i (CommRingCat.ofHom (algebraMap T (FractionRing T)))
      (CommRingCat.ofHom (MvPolynomial.C : T →+* MvPolynomial (Fin n) T)) := by
    intro n
    induction n with
    | zero =>
      refine LateralTheory.E.t_E3Cut.Good.of_equiv (n5 H q i T hAIC hq)
        (MvPolynomial.isEmptyAlgEquiv T (Fin 0)).symm.toRingEquiv _ ?_
      ext x
      simp
    | succ n ih =>
      refine LateralTheory.E.t_E3Cut.Good.of_equiv (n8 H q i _ _ hq hAR ih)
        (MvPolynomial.finSuccEquiv T n).symm.toRingEquiv _ ?_
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change (MvPolynomial.finSuccEquiv T n).symm (algebraMap T _ x) = algebraMap T (MvPolynomial (Fin (n + 1)) T) x
      exact AlgEquiv.commutes _ x
  exact n78 H q i _ hgood p
end UpperTheory.Et.E3
