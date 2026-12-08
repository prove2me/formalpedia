-- Prove2me | solution 3 for GlobalTheory.MinusculeCosetsProof.mem_intLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:53:57.676112+00:00
-- url     : https://prove2.me/submissions/75e83731-b82f-4274-b201-8344a86b49cd

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
theorem solution (A : Matrix (Fin n) (Fin n) O) (x : Fin n → F) :
    x ∈ intLattice F A ↔ ∃ v, inclVec O F n (A *ᵥ v) = x := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold intLattice; try unfold inclVec; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
