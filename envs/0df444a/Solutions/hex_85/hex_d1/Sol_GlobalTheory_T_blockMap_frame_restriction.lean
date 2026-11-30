-- Prove2me | solution 1 for GlobalTheory.T.blockMap_frame_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:51.480974+00:00
-- url     : https://prove2.me/submissions/039560e7-b9f2-4996-82dd-22e43d454a42

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestriction
import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_c4.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionStatement
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_f1.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_PtsBase_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (keep : Ψ × Fin N → Prop) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)), IsBlockMap κ v → (∀ k, k ∈ Set.range κ ↔ ((∀ p, M.blk p ≠ some k) ∨ ∃ p, keep p ∧ M.blk p = some k)) → (∀ z ∈ mcPts (mCoordIdeal (y ∘ v)), pBase M v z ∈ mcPts (mCoordIdeal M.x)) ∧ ∀ z z' : (Σ k, ιk k) → ℂ, SameOrbit z z' → SameOrbit (pBase M v z) (pBase M v z') := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.PFl.PtsBase.main | exact GlobalTheory.CompanionTheory.Ar.PB.PFl.PtsBase.main | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.PFl.PtsBase.main <;> assumption)
end _root_.GlobalTheory.T
