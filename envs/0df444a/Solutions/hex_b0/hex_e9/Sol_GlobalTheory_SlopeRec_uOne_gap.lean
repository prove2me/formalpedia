-- Prove2me | solution 1 for GlobalTheory.SlopeRec.uOne_gap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:22:24.623228+00:00
-- url     : https://prove2.me/submissions/18b98a5b-aa60-4208-8569-f9437a53378d

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities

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
theorem solution (j : ℕ) (τ : D.what₂.Tau) (i : ℕ) : uOne Q j τ i - uOne Q j τ (i + 1) = gapOne Q j τ i := by
  unfold uOne
  rcases lt_or_ge i (D.R.k - 2) with h | h
  · rw [sum_eq_sum_Ico_succ_bot h, Ico_eq_empty_of_le h.le, Ico_eq_empty_of_le (Nat.succ_le_of_lt h)]; simp
  · rw [Ico_eq_empty_of_le h, Ico_eq_empty_of_le (h.trans (Nat.le_succ i)), sum_Ico_succ_top h]; simp
