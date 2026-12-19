-- Prove2me | solution 1 for GlobalTheory.T.model_over_mod_p_lattice_permuted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T05:13:29.289291+00:00
-- url     : https://prove2.me/submissions/0e03b410-5b5f-4a04-bfd2-5666fe5558dd

import Mathlib
import Definitions.hex_8d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermuted
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_f9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermutedStatement
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_BundleOps_main
import Theorems.hex_39.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_CkLinePow_main
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_main
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CommonFlag_main
import Theorems.hex_11.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_FlagPairOfFrames_main
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BundleOfFamily_main
import Theorems.hex_d3.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Num_Cocycle_main
import Theorems.hex_99.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Num_Constants_main
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_0b.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamConstr_main
import Theorems.hex_56.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinLeft_main
import Theorems.hex_43.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinRight_main
import Theorems.hex_3d.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullExists_main
import Theorems.hex_d6.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagFrame_main
import Theorems.hex_18.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullFlagPair_main
import Theorems.hex_ad.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullSubQuot_main
import Theorems.hex_db.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotEquivIso_main
import Theorems.hex_34.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotIsoCk_main
import Theorems.hex_13.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Num_RelK_main
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_ScalarFlags_main
import Theorems.hex_52.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_main
import Theorems.hex_13.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotFlags_main
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_RootIndep_main
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_CompanionTheory_ChernFlagPairRootPolynomial_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_a9.hex_d6.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagModelValue_main
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagPlainValue_main
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_CompanionTheory_CommAlg_JoinPullbackAlt_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_32.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
import Theorems.hex_01.hex_6b.Thm_PositivityTheory_Xgn_A_pull_line_main
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_SimplexSum_main
import Theorems.hex_79.hex_78.Thm_UpperTheory_Reformulated_B_Ydb6_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → ∀ {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} [Fintype Sg] {r s : Sg → ℕ} (p : ℕ), p.Prime → ∀ (w : O) (χ : Sg → F → O) (φ : Equiv.Perm Sg) (D : (∀ k, ι k) → LieLatticeData Ω F n Sg r s), IsLatticeFamily O x p w χ φ D → (∀ c, mseg x c ≠ 0 → (D c).Good₁ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))) → (∀ c, mseg x c ≠ 0 → (D c).Good₂ (chartRing O (mseg x) c) p (fun τ a => algebraMap O Ω (χ τ a))) → (∀ c, mseg x c ≠ 0 → (D c).Facts (chartRing O (mseg x) c) p (algebraMap O Ω w) (fun τ a => algebraMap O Ω (χ τ a)) φ) → (∀ τ i, ∃ (u : Ω) (a : _ → ℤ), u ≠ 0 ∧ IsLine O x u a fun c => (D c).xId (fun a => algebraMap O Ω (χ τ a)) i) → ∀ (Xb : Sg → Fin n → ChartBundle O (mseg x) 1 Ω) (T : ChartBundle O (mseg x) 1 Ω), (∀ τ i c, mseg x c ≠ 0 → (Xb τ i).lat c = (D c).xId (fun a => algebraMap O Ω (χ τ a)) i) → IsLine O x 1 0 T.lat → ∀ (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (Fin (r τ) → Ω)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (Fin (s τ) → Ω)), HasBundles O x D Lie W Om OmHT → ∀ τ, ∀ (k : ℕ), 1 ≤ k → k ≤ d + 1 → ∀ (q : ℕ) (L : Fin q → K → ℤ) (Q : MvPolynomial (Fin q) ℤ), Q.IsHomogeneous (d + 1 - k) → (k : ℤ) * rootNum O x d (r (φ τ)) (Lie (φ τ)) (psum (Fin (r (φ τ))) ℤ (k - 1)) L Q (p : O) = (-1) ^ (k - 1) * ∑ i, (ck O x d 1 (Xb (φ τ) i) T k L Q - (p : ℤ) ^ k * ck O x d 1 (Xb τ i) T k L Q) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.RelK.main | exact GlobalTheory.CompanionTheory.Ar.Num.RelK.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.RelK.main <;> assumption)
end _root_.GlobalTheory.T
