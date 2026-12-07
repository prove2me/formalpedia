-- Prove2me | solution 2 for GlobalTheory.NormalCore.box_eq_ebox
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:44:45.436198+00:00
-- url     : https://prove2.me/submissions/e87de25f-152b-47b8-bb46-390987aa8d37

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {A D : Type} (ϖ : kˣ) (C : Matrix A D k) (e : A → ℕ) :
    GlobalTheory.RankCoinv.box ϖ C e = ebox ϖ C (fun i _ => e i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
