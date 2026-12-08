-- Prove2me | solution 2 for GlobalTheory.VacRead.mem_lsB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:08:55.405137+00:00
-- url     : https://prove2.me/submissions/d65f82cf-b4d6-4bae-9790-b8ae4dac615d

import Mathlib
import Definitions.hex_bb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelIntG
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.VacRead
theorem solution {D : Formalism.BasicNotions.D7} {cc : Ideal (𝓞 D.host.K)} {r : D.host.E} {a : ℕ} {y : Fin a → D.host.E} :
    y ∈ lsB D cc r a ↔ ∀ i, y i ∈ bInv D cc r := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold lsB; try unfold bInv; first | tauto | simp_all | grind | aesop)
