-- Prove2me | solution 1 for GlobalTheory.LowTypeRestriction.exists_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:53.72184+00:00
-- url     : https://prove2.me/submissions/528a6ef6-78a9-48af-a834-e6dadf7a03c4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKTypeOfMap
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Theorems.hex_ae.hex_b0.Thm_GlobalTheory_LowTypeRestriction_dist_le_of_distOne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.LowTypeRestriction
open Formalism.MainNotions.S GlobalTheory.GardingVec
namespace GlobalTheory.LowTypeRestriction
theorem _root_.solution {n : ℕ} {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : Set (Matrix (Fin n) (Fin n) ℂ), IsCompact C ∧ C ⊆ U ∧ ∀ x, distOne x ≤ δ → x ∈ C := by
  obtain ⟨δ, hδ, hs⟩ := (Metric.nhds_basis_closedBall (α := Fin n → Fin n → ℂ)
    (x := (1 : Matrix (Fin n) (Fin n) ℂ))).mem_iff.1 hU
  exact ⟨δ ^ 2, by positivity, Metric.closedBall (α := Fin n → Fin n → ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) δ,
    isCompact_closedBall (α := Fin n → Fin n → ℂ) _ _, hs, fun x hx => dist_le_of_distOne hδ.le hx⟩
end GlobalTheory.LowTypeRestriction
