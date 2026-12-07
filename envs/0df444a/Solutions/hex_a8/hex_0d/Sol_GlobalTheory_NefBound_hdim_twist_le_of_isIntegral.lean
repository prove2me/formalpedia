-- Prove2me | solution 1 for GlobalTheory.NefBound.hdim_twist_le_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:58:45.491909+00:00
-- url     : https://prove2.me/submissions/125c10d4-ef46-4c4b-8e73-eb7a8efdbd06

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubschemeSubset
import Definitions.hex_0e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfForallIsPsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_ff.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIntersectionNumberEqGenericRankMul
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_dc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyDimTwistBoundOfShortExactStatement
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthStructureStatement
import Definitions.hex_8e.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthTwist
import Definitions.hex_9d.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestFurther
import Definitions.hex_15.hex_86.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NefNumerics_NefRiemannRoch_HigherCohomologyGrowthCoherent
import Theorems.hex_f5.hex_33.Thm_GlobalTheory_NefBound_le_natCast_of_lt_succ
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_98.hex_b2.Thm_GlobalTheory_IsAmpleLB_eventually_isGloballyGenerated_twist
import Theorems.hex_4b.hex_fd.Thm_GlobalTheory_QCoh_suppDim_le
import Theorems.hex_5e.hex_93.Thm_GlobalTheory_T_higher_cohomology_growth_structure
import Theorems.hex_a3.hex_c9.Thm_GlobalTheory_T_higher_cohomology_growth_twist
import Theorems.hex_c2.hex_ae.Thm_GlobalTheory_T_sheafCohomologyDim_twist_bound_of_shortExact
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_c7.hex_17.Thm_GlobalTheory_VB_exists_germ_ne_zero
import Theorems.hex_f6.hex_0a.Thm_GlobalTheory_VB_genRank_cokernel
import Theorems.hex_89.hex_de.Thm_GlobalTheory_VB_genRank_twist
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_c5.hex_3b.Thm_GlobalTheory_VB_mono_sectionHom
import Theorems.hex_d2.hex_4f.Thm_GlobalTheory_VB_suppDim_lt_of_genRank_eq_zero
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
set_option autoImplicit false
noncomputable section
open GlobalTheory.VB
namespace GlobalTheory.NefBound
theorem _root_.solution : ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [IsIntegral X] [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ (d : ℕ) (L : LB X), IsNef k L → topologicalKrullDim X ≤ (d + 1 : ℕ) → (∀ (E : X.Modules) [IsFiniteQC E], suppDim E ≤ (d : ℕ) → ∀ j, 0 < j → (∃ C : ℕ, ∀ m : ℕ, hdim k (twist E (lbPow L m)) j ≤ C * (d * (m + 1) ^ (d - 1)))) → ∀ (G : X.Modules) [IsFiniteQC G], ∀ i, 0 < i → (∃ C : ℕ, ∀ m : ℕ, hdim k (twist G (lbPow L m)) i ≤ C * ((d + 1) * (m + 1) ^ d)) := by
  intro k _ _ X _ _ hp d L hL hd hE
  obtain ⟨_, A, hA⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hp
  suffices H : ∀ r : ℕ, ∀ (G : X.Modules) [IsFiniteQC G], genRank G = r → ∀ i, 0 < i →
      ∃ C : ℕ, ∀ m : ℕ, hdim k (twist G (lbPow L m)) i ≤ C * ((d + 1) * (m + 1) ^ d) by
    intro G _
    exact H _ G rfl
  intro r
  induction r with
  | zero =>
    intro G _ h i hi
    have hs : suppDim G ≤ (d : WithBot ℕ∞) :=
      GlobalTheory.NefBound.le_natCast_of_lt_succ (suppDim_lt_of_genRank_eq_zero hd h)
    obtain ⟨C, hC⟩ := hE G hs i hi
    refine ⟨C, fun m => (hC m).trans (Nat.mul_le_mul_left _ ?_)⟩
    exact Nat.mul_le_mul (Nat.le_succ d) (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.sub_le d 1))
  | succ r ih =>
    intro G _ h i hi
    obtain ⟨n, hn⟩ := (hA.eventually_isGloballyGenerated_twist G).exists
    have hM := isLB_lbPow hA.isLB n
    have := Twist.isFiniteQC_twist (F := G) hM
    have hr : genRank (twist G (lbPow A n)) = r + 1 := (genRank_twist hM).trans h
    obtain ⟨s, hs⟩ := exists_germ_ne_zero hn (by omega)
    have := mono_sectionHom s hs
    have e₃ := genRank_cokernel (QCoh.sectionHom s)
    rw [(isVB_structureModule X).genRank_eq, hr] at e₃
    let S := ShortComplex.mk (QCoh.sectionHom s) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hQ : IsFiniteQC S.X₃ := inferInstanceAs (IsFiniteQC (cokernel (QCoh.sectionHom s)))
    have h1 : IsFiniteQC S.X₁ := inferInstanceAs (IsFiniteQC (structureModule X))
    have hbd : ∀ i, 0 < i → ∃ C : ℕ, ∀ m : ℕ,
        hdim k (twist (twist G (lbPow A n)) (lbPow L m)) i ≤ C * ((d + 1) * (m + 1) ^ d) :=
      fun i hi => GlobalTheory.T.sheafCohomologyDim_twist_bound_of_shortExact k X hp L hL.isLB S hS h1 hQ i _
        (GlobalTheory.T.higher_cohomology_growth_structure k X hp d L hL hd hE i hi) (ih (cokernel (QCoh.sectionHom s)) (by omega) i hi)
    obtain ⟨C, hC⟩ := GlobalTheory.T.higher_cohomology_growth_twist k X hp d L hL.isLB hE (twist G (lbPow A n))
      ((QCoh.suppDim_le _).trans hd) _ (isLB_lbZPow hM (-1)) hbd i hi
    refine ⟨C, fun m => ?_⟩
    exact (hdim_congr k i ((twistFunctor (lbPow L m)).mapIso (Twist.twistTwistZNegOneIso G hM))).symm.trans_le (hC m)
end GlobalTheory.NefBound
