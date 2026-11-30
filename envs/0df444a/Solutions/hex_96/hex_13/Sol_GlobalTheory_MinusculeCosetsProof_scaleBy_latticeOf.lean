-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.scaleBy_latticeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:40.576975+00:00
-- url     : https://prove2.me/submissions/64678f1d-a634-40e8-af0a-094c3fe72ed0

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_MinusculeCosetsProof_mem_intLattice
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_MinusculeCosetsProof_inclVec_mulVec
import Theorems.hex_c0.hex_e4.Thm_GlobalTheory_MinusculeCosetsProof_mem_scaleBy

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
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution {a : O} {t : GL (Fin n) F} {D : Matrix (Fin n) (Fin n) O}
    (hD : a • (t : Matrix (Fin n) (Fin n) F) = D.map (algebraMap O F)) (k : GL (Fin n) O) :
    scaleBy O a (latticeOf O (Matrix.GeneralLinearGroup.map (algebraMap O F) k * t)) =
      intLattice F ((k : Matrix (Fin n) (Fin n) O) * D) := by
  have key : ∀ v : Fin n → O,
      a • (((Matrix.GeneralLinearGroup.map (algebraMap O F) k * t : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) *ᵥ (fun i => algebraMap O F (v i))) =
      inclVec O F n (((k : Matrix (Fin n) (Fin n) O) * D) *ᵥ v) := by
    intro v
    rw [inclVec_mulVec, Matrix.map_mul, ← hD, Matrix.mul_smul, Matrix.smul_mulVec]
    rfl
  ext x
  rw [mem_scaleBy, mem_intLattice]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, rfl⟩ := (mem_latticeOf O _ _).1 hy
    exact ⟨v, (key v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, (mem_latticeOf O _ _).2 ⟨v, rfl⟩, key v⟩
end GlobalTheory.MinusculeCosetsProof
