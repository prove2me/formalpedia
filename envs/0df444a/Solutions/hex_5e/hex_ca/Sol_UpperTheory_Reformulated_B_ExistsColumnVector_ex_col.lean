-- Prove2me | solution 1 for UpperTheory.Reformulated.B.ExistsColumnVector.ex_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:59.119157+00:00
-- url     : https://prove2.me/submissions/94cc858c-3f2c-4f90-8717-5fde133b0308

import Mathlib
import Definitions.hex_ca.hex_50.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsColumnVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.ExistsColumnVector
theorem _root_.solution :
    ∀ {k : Type} [inst : Field k] {n : ℕ} (v : Fin (n + (1 : ℕ)) → k),
    v ≠ (0 : Fin (n + (1 : ℕ)) → k) →
      ∃ (q : GL (Fin (n + (1 : ℕ))) k),
        (↑q : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k).mulVec (Pi.single (0 : Fin (n + (1 : ℕ))) (1 : k)) =
          v := by
  intro k _ n v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  have h1 : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k).updateCol i v).det = v i := by
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  have h2 : (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k).updateCol i v).submatrix id
      (Equiv.swap 0 i)).det ≠ 0 := by
    rw [Matrix.det_permute', h1]
    refine mul_ne_zero ?_ hi'
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 i)) with h | h <;> simp [h]
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ h2, ?_⟩
  ext j
  simp [Matrix.mulVec_single_one, Matrix.GeneralLinearGroup.mkOfDetNeZero]
end UpperTheory.Reformulated.B.ExistsColumnVector
