-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HhGraded.map_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:56.787944+00:00
-- url     : https://prove2.me/submissions/0e4485f6-4fe5-44f1-8455-52e8e4c348e9

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeCoordinateGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HhGraded
open GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num.HhGraded
theorem _root_.solution {Ω : Type} [Field Ω] {n : ℕ} (ρ : (Fin n → Ω) →ₗ[Ω] (Fin n → Ω)) (l : Fin n → Ω) :
    ρ l = ∑ j, l j • ρ (Pi.single j 1) := by
  have h : l = ∑ j, l j • (Pi.single j 1 : Fin n → Ω) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul]
end GlobalTheory.CompanionTheory.Ar.Num.HhGraded
