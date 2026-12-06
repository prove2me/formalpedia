-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Inhab.inhabited_at_large_scale
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:19.118161+00:00
-- url     : https://prove2.me/submissions/b48208e7-4c54-481c-9bf2-dbadc7e12a2a

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_Diag_PG_Inhab_exists_rankNums
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_Diag_PG_Inhab_exists_record
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
theorem solution (eps CD CG : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hCD : 0 ≤ CD) (hCG : 0 < CG) :
    (∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ (m e k : ℕ) (lrd Del : ℝ), Even m ∧ Even k ∧
      RankNums x eps CD m ((2 * 2 ^ e : ℕ) : ℝ) k lrd Del) ∧
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → 1 < x ∧ ∃ (D : D7) (eta : ℝ), D.host.TT.Nonempty ∧ (∃ τ, Top D τ) ∧ (∃ τ, ¬ Top D τ) ∧
      Glob D x eps CD 9 1 ∧ OneScale D x eps eta ∧ Nodes D x eps ∧ Labels D x eps CG := by
  refine ⟨?_, exists_record eps CD CG h0 h1 hCD hCG⟩
  obtain ⟨x0, h⟩ := exists_rankNums eps CD h0 h1 hCD
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨m, e, k, Del, a1, a2, a3, -⟩ := h x hx
  exact ⟨m, e, k, 1, Del, a1, a2, a3⟩
