-- Prove2me | solution 1 for GlobalTheory.SphJet.vmstab_inK_ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:41.893453+00:00
-- url     : https://prove2.me/submissions/c133813e-6216-440e-9dc6-ec5c54046b21

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderK
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SphJet
variable {n : ℕ}
namespace GlobalTheory.SphJet
theorem _root_.solution {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (h : Formalism.REAL.inK ε Y) : Yᴴ = -Y := by
  obtain ⟨hG, hc⟩ := h
  have hJ := Jm_mul_self ε
  unfold Formalism.REAL.inG at hG
  calc Yᴴ = Yᴴ * (Formalism.REAL.Jm ε * Formalism.REAL.Jm ε) := by rw [hJ, Matrix.mul_one]
    _ = (Yᴴ * Formalism.REAL.Jm ε) * Formalism.REAL.Jm ε := by rw [Matrix.mul_assoc]
    _ = -(Formalism.REAL.Jm ε * Y) * Formalism.REAL.Jm ε := by rw [eq_neg_of_add_eq_zero_left hG]
    _ = -(Y * Formalism.REAL.Jm ε) * Formalism.REAL.Jm ε := by rw [← hc]
    _ = -Y := by rw [Matrix.neg_mul, Matrix.mul_assoc, hJ, Matrix.mul_one]
end GlobalTheory.SphJet
