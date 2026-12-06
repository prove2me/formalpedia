-- Prove2me | solution 1 for GlobalTheory.SlopeRec.remW_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:53.22249+00:00
-- url     : https://prove2.me/submissions/f3f6592e-688b-467a-ad85-aaee5ca20ce3

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Theorems.hex_b0.hex_e9.Thm_GlobalTheory_SlopeRec_uOne_gap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
theorem solution (j : ℕ) (τ : D.what₂.Tau) (i : ℕ) :
    0 ≤ remW Q j τ i - remW Q j τ (i + 1) ∧ remW Q j τ i - remW Q j τ (i + 1) ≤ tN Q + placeRankTwoOne.dimY D := by
  have hp : (0 : ℤ) < ((tN Q + placeRankTwoOne.dimY D + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos _
  have e : remW Q j τ i - remW Q j τ (i + 1) =
      (aW D j τ i - aW D j τ (i + 1)) % ((tN Q + placeRankTwoOne.dimY D + 1 : ℕ) : ℤ) := by
    have h := uOne_gap Q j τ i
    rw [gapOne] at h
    rw [Int.emod_def, ← h, remW, remW]; ring
  rw [e]
  have h2 := Int.emod_lt_of_pos (aW D j τ i - aW D j τ (i + 1)) hp
  exact ⟨Int.emod_nonneg _ hp.ne', by push_cast at h2 ⊢; omega⟩
