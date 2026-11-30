-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_chartForm_agree_2e132de37848
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:35.535423+00:00
-- url     : https://prove2.me/submissions/4ea1ea2e-a48e-4ced-b1e2-43ef705198d4

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {P : ArithVariety n} {a : ι → ℤ} {num den : MvPolynomial (Coord n) ℤ}
    (hden : den ∉ P.ideal) {c c' : (k : ι) → Fin (n k + 1)} {d d' : ι → ℕ}
    {e e' : MvPolynomial (Coord n) ℤ} (he : IsChartForm P a num den c d e)
    (he' : IsChartForm P a num den c' d' e') {F : Type*} [CommRing F] {z : Cone n F}
    (hz : z ∈ P.points F) :
    evalCone z e * evalCone z (chartMonomial c' d') = evalCone z e' * evalCone z (chartMonomial c d) := by
  have hmem : den * (e * chartMonomial c' d' - e' * chartMonomial c d) ∈ P.ideal := by
    have : den * (e * chartMonomial c' d' - e' * chartMonomial c d) =
        (den * e - num * chartMonomial c d) * chartMonomial c' d' -
          (den * e' - num * chartMonomial c' d') * chartMonomial c d := by ring
    rw [this]
    exact P.ideal.sub_mem (P.ideal.mul_mem_right _ he.2) (P.ideal.mul_mem_right _ he'.2)
  have h2 := (P.isPrime.mem_or_mem hmem).resolve_left hden
  have h3 := hz.2 _ h2
  simp only [evalCone, eval₂_sub, eval₂_mul] at h3 ⊢
  exact sub_eq_zero.mp h3
end GroundTheory.Heights₂.Heights
