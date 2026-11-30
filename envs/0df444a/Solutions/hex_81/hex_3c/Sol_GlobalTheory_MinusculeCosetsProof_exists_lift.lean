-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:02.039256+00:00
-- url     : https://prove2.me/submissions/0e919976-a145-4367-980f-d2d6e13d8eb8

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
variable [IsLocalRing O]
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution (M : Matrix (Fin n) (Fin n) (ResidueField O)) (hM : IsUnit M.det) :
    ∃ k : GL (Fin n) O, (k : Matrix (Fin n) (Fin n) O).map (residue O) = M := by
  choose A hA using fun i j => residue_surjective (M i j)
  have hAM : (Matrix.of A).map (residue O) = M := by
    ext i j
    exact hA i j
  have : IsUnit (Matrix.of A).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hAM]
    exact hM.ne_zero
  obtain ⟨k, hk⟩ := (Matrix.isUnit_iff_isUnit_det _).2 this
  exact ⟨k, hk ▸ hAM⟩
end GlobalTheory.MinusculeCosetsProof
