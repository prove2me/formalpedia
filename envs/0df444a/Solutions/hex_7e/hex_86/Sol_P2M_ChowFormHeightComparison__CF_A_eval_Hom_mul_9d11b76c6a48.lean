-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_eval_Hom_mul_9d11b76c6a48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:15.74355+00:00
-- url     : https://prove2.me/submissions/990268d7-3bda-4c45-8842-fb6386ec9f4e

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_fa.hex_e6.Thm_P2M_ChowFormHeightComparison__CF_A_cone_of_homog_73fe1d7e28b0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) (a : A) :
    eval₂Hom c (fun j => t j * a) g = eval₂Hom c t g * a ^ d := by
  have e : (Polynomial.evalRingHom a).comp (cone c t) = eval₂Hom c fun j => t j * a :=
    MvPolynomial.ringHom_ext (fun r => by simp [cone]) fun j => by simp [cone]
  rw [← e, RingHom.comp_apply, cone_of_homog c t hg]
  simp
end ChowFormHeightComparison₂.CF.A
