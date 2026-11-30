-- Prove2me | solution 1 for GlobalTheory.T.centralIdempotent_mul_mirabolicDetAverage_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:13.888136+00:00
-- url     : https://prove2.me/submissions/a31780d7-3957-407e-92a1-960a8e0c6551

import Mathlib
import Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZeroStatement
import Theorems.hex_0d.hex_f6.Thm_GlobalTheory_MirAvg_zOf_mul_mirEl_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (r : ℕ) (ψ : Gn g r → ℂ), IsIrr ψ → ∀ (θ : (ZMod g)ˣ →* ℂˣ) (a : Fin r → ZMod g)
    (b : Bool), tr (mirEl θ a b) ψ = 0 → zOf ψ * mirEl θ a b = 0 := by
  first | exact @GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero | exact GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero | (intros; apply GlobalTheory.MirAvg.zOf_mul_mirEl_eq_zero <;> assumption)
end _root_.GlobalTheory.T
