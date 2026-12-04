-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.br_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:34:27.259516+00:00
-- url     : https://prove2.me/submissions/e2bb4f85-15dd-4128-87ee-a22be02cca65

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (X Y : lie (Jm ε)) : (Y * X - X * Y : Mx n) ∈ lie (Jm ε) := by
  have h1 : (X : Mx n)ᴴ * Jm ε = -(Jm ε * X) := eq_neg_of_add_eq_zero_left X.2
  have h2 : (Y : Mx n)ᴴ * Jm ε = -(Jm ε * Y) := eq_neg_of_add_eq_zero_left Y.2
  show (Y * X - X * Y : Mx n)ᴴ * Jm ε + Jm ε * (Y * X - X * Y) = 0
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, sub_mul, mul_assoc, mul_assoc, h1, h2, mul_neg, mul_neg,
    ← mul_assoc, ← mul_assoc, h1, h2]
  noncomm_ring
end GlobalTheory.TypeSum.SmoothFrechet
