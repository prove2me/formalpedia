-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.reduction_intLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:31.090771+00:00
-- url     : https://prove2.me/submissions/e1198411-3eeb-4b23-99e8-40c800c318de

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_c9.hex_f8.Thm_GlobalTheory_MinusculeCosetsProof_inclVec_injective
import Theorems.hex_fa.hex_f1.Thm_GlobalTheory_MinusculeCosetsProof_residue_mulVec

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
theorem _root_.solution (hinj : Function.Injective (algebraMap O F))
    (A : Matrix (Fin n) (Fin n) O) :
    reduction O (intLattice F A) = LinearMap.range (A.map (residue O)).mulVecLin := by
  ext w
  constructor
  · rintro ⟨v, ⟨u, hu⟩, rfl⟩
    have : A *ᵥ u = v := inclVec_injective hinj hu
    subst this
    exact ⟨_, (residue_mulVec A u).symm⟩
  · rintro ⟨u, rfl⟩
    choose v hv using fun i => residue_surjective (u i)
    refine ⟨A *ᵥ v, ⟨v, rfl⟩, ?_⟩
    rw [residue_mulVec, Matrix.mulVecLin_apply]
    congr 1
    exact funext hv
end GlobalTheory.MinusculeCosetsProof
