-- Prove2me | solution 1 for GlobalTheory.Proof.WeightSequenceEntries.growth_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:59:52.504613+00:00
-- url     : https://prove2.me/submissions/992f27bb-8d08-45e7-b577-19d1522d082d

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_44.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedLastEntry
import Definitions.hex_ef.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSequenceGuards
import Theorems.hex_f0.hex_1c.Thm_GlobalTheory_Proof_WeightSequenceEntries_unitSq_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.WeightSequenceEntries
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
theorem solution {ι : Type} [Fintype ι] {a b : ℕ} (G : VCx ι a b → ℂ) (S : ℝ) (r : ι → ℝ) :
    (∀ z, ‖G z‖ ≤ S * Real.exp (PaddedWittNormSquare.unitNormSq r z / 2)) ↔
      ∀ z, ‖G z‖ ≤ S * Real.exp (PaddedLastEntry.unitSq r z / 2) := by
  simp only [unitSq_eq]
