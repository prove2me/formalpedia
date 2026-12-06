-- Prove2me | solution 2 for GlobalTheory.TypeSum.EigenSpan.inK_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:29.905369+00:00
-- url     : https://prove2.me/submissions/927531c7-5e78-4106-b5e5-027dd38fe523

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
import Definitions.hex_b9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsOrthonormalEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.EigenSpan
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.TypeSum.EigenSpan
theorem _root_.solution {X : Mx n} (hX : X ∈ lieSet ε) (hXs : Xᴴ = -X) (t : ℝ) : Formalism.REAL.inK ε ((t : ℂ) • X) := by
  have h0 : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := hX
  have hc : X * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * X := by
    rw [hXs, Matrix.neg_mul] at h0
    exact neg_add_eq_zero.1 h0
  refine ⟨?_, ?_⟩
  · show ((t : ℂ) • X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * ((t : ℂ) • X) = 0
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, ← smul_add, h0,
      smul_zero]
  · rw [smul_mul_assoc, mul_smul_comm, hc]
end GlobalTheory.TypeSum.EigenSpan
