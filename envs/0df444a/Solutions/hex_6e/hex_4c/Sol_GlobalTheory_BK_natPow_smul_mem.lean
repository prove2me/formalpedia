-- Prove2me | solution 1 for GlobalTheory.BK.natPow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:36.747788+00:00
-- url     : https://prove2.me/submissions/45a21719-5355-4fb3-b872-bb64c7b95ae2

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasisStatement
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_e0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLpowEisensteinPowTwistedDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {a : ℕ} {ι : Type}
namespace GlobalTheory.BK
theorem _root_.solution {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] [Module K M]
    (W : Submodule R M) (l n : ℕ) {x : M} (hx : x ∈ W) : (l : K) ^ n • x ∈ W := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact W.nsmul_mem hx _
end GlobalTheory.BK
