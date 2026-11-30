-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.scaleBy_std_le_intLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:53:03.874135+00:00
-- url     : https://prove2.me/submissions/fadd2265-93f9-4aaa-bd9e-08d23cf7f8cd

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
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
theorem _root_.solution {ϖ : O} {D D' : Matrix (Fin n) (Fin n) O}
    (h : D * D' = ϖ • (1 : Matrix (Fin n) (Fin n) O)) (k : GL (Fin n) O) :
    scaleBy O ϖ (stdLattice O F n) ≤ intLattice F ((k : Matrix (Fin n) (Fin n) O) * D) := by
  intro x hx
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := (mem_scaleBy _ _ _).1 hx
  refine ⟨(D' * ((k⁻¹ : GL (Fin n) O) : Matrix (Fin n) (Fin n) O)) *ᵥ v, ?_⟩
  rw [← map_smul]
  change inclVec O F n _ = _
  congr 1
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc D, h,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.mul_inv, Matrix.smul_mulVec,
    Matrix.one_mulVec]
end GlobalTheory.MinusculeCosetsProof
