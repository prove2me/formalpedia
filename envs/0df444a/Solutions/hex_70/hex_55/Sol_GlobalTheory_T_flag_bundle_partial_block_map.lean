-- Prove2me | solution 1 for GlobalTheory.T.flag_bundle_partial_block_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:11:13.769844+00:00
-- url     : https://prove2.me/submissions/8f3243fe-6319-43d4-b3eb-7f577ea84863

import Mathlib
import Definitions.hex_3d.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMap
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_bc.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagBundlePartialBlockMapStatement
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_7e.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Cover_main
import Theorems.hex_34.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Ext_main
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Fwd_main
import Theorems.hex_3c.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Onto_main
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Orb_main
import Theorems.hex_e4.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_PCont_main
import Theorems.hex_36.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_POpn_main
import Theorems.hex_f1.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_PtsBase_main
import Theorems.hex_af.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_98.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Cover_main
import Theorems.hex_41.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_main
import Theorems.hex_70.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_main
import Theorems.hex_90.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Orb_main
import Theorems.hex_c9.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_30.hex_cc.Thm_UpperTheory_Reformulated_B_MinorDeterminants_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (Rb : AnLogRes (mCoordIdeal M.x) ⊤ n), d = n + Fintype.card Ψ * (j.choose 2 + (N - j).choose 2) → ∀ (keep : Ψ × Fin N → Prop) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)), IsBlockMap κ v → (∀ k, k ∈ Set.range κ ↔ ((∀ p, M.blk p ≠ some k) ∨ ∃ p, keep p ∧ M.blk p = some k)) → ∃ (e : ℕ) (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e), ((∀ p, keep p) → e = d) ∧ ∃ pr : R.X → Rb.X, HoloMap R.A Rb.A pr ∧ (∀ x, ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x x ∧ SameOrbit (basePart M.blk z) (Rb.lift (pr x) (pr x))) ∧ ∀ x, ∃ (ψ : OpenPartialHomeomorph R.X (Fin e → ℂ)) (kb : Fin Rb.A.n) (σ : Fin n ↪ Fin e), IsCompatChart R.A ψ ∧ x ∈ ψ.source ∧ (∀ x' ∈ ψ.source, pr x' ∈ (Rb.A.chart kb).source ∧ ∀ i, Rb.A.chart kb (pr x') i = ψ x' (σ i)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.PFl.main | exact GlobalTheory.CompanionTheory.Ar.PB.PFl.main | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.PFl.main <;> assumption)
end _root_.GlobalTheory.T
