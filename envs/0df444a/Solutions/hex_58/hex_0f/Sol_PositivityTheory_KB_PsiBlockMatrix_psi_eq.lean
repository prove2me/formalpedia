-- Prove2me | solution 1 for PositivityTheory.KB.PsiBlockMatrix.psi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:15.830475+00:00
-- url     : https://prove2.me/submissions/27f3f657-939d-47ff-b870-990dc6467e03

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PsiBlockMatrix
namespace PositivityTheory.KB.PsiBlockMatrix
theorem _root_.solution (R : Type) [CommRing R] (q n : ℕ) :
    psi R q n = (blk R q n).comp (MonoidHom.pi fun _ : Fin q => MonoidHom.id (GL (Fin n) R)) := by
  ext A i j
  have hs : ∀ x : Fin (q * n), (ee q n).symm x = (x.modNat, x.divNat) := fun _ => rfl
  simp [psi, blk, blkM, hs, blockDiagonal_apply, Matrix.one_apply]
end PositivityTheory.KB.PsiBlockMatrix
