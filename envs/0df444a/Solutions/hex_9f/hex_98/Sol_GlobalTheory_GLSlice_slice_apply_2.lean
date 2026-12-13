-- Prove2me | solution 2 for GlobalTheory.GLSlice.slice_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:22.733724+00:00
-- url     : https://prove2.me/submissions/83f4dbea-f70c-4afa-bb9f-0228e782fa52

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Theorems.hex_83.hex_a8.Thm_GlobalTheory_Dec_slice_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b : ℕ} (f : Fin b ↪ Fin a)
theorem solution (g : GA E a) (ψ : Sm E a) (m : GA E b) : (slice f g ψ).1 m = ψ.1 (g * embGL f m) := by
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
  | (try unfold slice; try unfold embGL; first | rfl | simp_all | ring | omega | grind | aesop)
