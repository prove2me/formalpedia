-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.mem_stdLat_iff_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:35.308427+00:00
-- url     : https://prove2.me/submissions/1ea19e8f-f8ed-4d23-9e42-3b7967d0db5f

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_65.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembershipStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
theorem solution (R : Subalgebra o Ω) {ι : Type} (v : ι → Ω) :
    v ∈ stdLat R ι ↔ ∀ i, v i ∈ R := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold stdLat; first | tauto | simp_all | grind | aesop)
