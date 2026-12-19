-- Prove2me | solution 1 for GlobalTheory.T.uniformizer_model_perm_module_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:55:27.814702+00:00
-- url     : https://prove2.me/submissions/895ff325-8392-43de-8b16-1efda7e309f4

import Mathlib
import Definitions.hex_b5.hex_58.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UniformizerModelPermModuleLattice
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UniformizerModelPermModuleLatticeStatement
import Theorems.hex_7c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Num_BundleOfFamily_main
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_56.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinLeft_main
import Theorems.hex_43.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagModelJoinRight_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Num_PullExists_main
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_RootIndep_main
import Theorems.hex_be.hex_5f.Thm_GlobalTheory_CompanionTheory_ChernFlagPairRootPolynomial_main
import Theorems.hex_09.hex_e6.Thm_GlobalTheory_CompanionTheory_CkRelations_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_a9.hex_d6.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagModelValue_main
import Theorems.hex_21.hex_bf.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagPlainValue_main
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_CompanionTheory_CommAlg_JoinPullbackAlt_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_32.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HsymmShiftProof_main_e040666f8a69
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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (ϖ : O), Irreducible ϖ → ∀ (d : ℕ), GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O x) d → ∀ {Sg : Type} {r s : Sg → ℕ} (p : ℕ), (p : O) ≠ 0 → ∀ (φ : Equiv.Perm Sg) {VL VO : Sg → Type} [∀ τ, AddCommGroup (VL τ)] [∀ τ, Module Ω (VL τ)] [∀ τ, AddCommGroup (VO τ)] [∀ τ, Module Ω (VO τ)] (Lie W : ∀ τ, ChartBundle O (mseg x) (r τ) (VL τ)) (Om OmHT : ∀ τ, ChartBundle O (mseg x) (s τ) (VO τ)), (∀ τ, SameGeneric O x (Lie τ) (W τ) ∧ SameGeneric O x (Om τ) (OmHT τ)) → CkRelations O x d p φ Lie W Om OmHT → ∀ (lie : ∀ τ, LocPair ι O (Fin (r τ))) (om : ∀ τ, LocPair ι O (Fin (s τ))), (∀ τ, (∃ b b' : Module.Basis (Fin (r τ)) Ω (VL τ), IsFlagPair ϖ x (Lie τ) (W τ) b b' (lie τ).x (lie τ).x' (lie τ).f (lie τ).g) ∧ ∃ b b' : Module.Basis (Fin (s τ)) Ω (VO τ), IsFlagPair ϖ x (Om τ) (OmHT τ) b b' (om τ).x (om τ).x' (om τ).f (om τ).g) → Relations (pointIdeal O x) d p φ lie om := by
  first | exact @GlobalTheory.CompanionTheory.CkRelations.main | exact GlobalTheory.CompanionTheory.CkRelations.main | (intros; apply GlobalTheory.CompanionTheory.CkRelations.main <;> assumption)
end _root_.GlobalTheory.T
