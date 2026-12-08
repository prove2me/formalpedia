-- Prove2me | solution 3 for GlobalTheory.IndEq.place_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:48:22.966636+00:00
-- url     : https://prove2.me/submissions/a651477c-865f-4246-9fce-19f6db478351

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (b : Fin 2 → ℕ) (i : Fin (b 1)) :
    pairPlace b rfl ⟨1, i⟩ = finSumFinEquiv (Sum.inr i : Fin (b 0) ⊕ Fin (b 1)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
