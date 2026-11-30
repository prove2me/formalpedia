-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.D_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:17:11.445034+00:00
-- url     : https://prove2.me/submissions/070d8bbf-16ad-454c-ae23-4ddcfba2ed2c

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_a2.hex_84.Thm_PI_ComplexConjugateDerivative_vel_sum
import Theorems.hex_fe.hex_5e.Thm_PI_ComplexConjugateDerivative_D_eq_fderiv
import Theorems.hex_50.hex_23.Thm_PI_ComplexConjugateDerivative_ss_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {b : Bool} {N : ℕ} {e : Fin N → B.Mat k r} {c : Fin N → ℝ} {X g : B.Mat k r}
    {f : B.Mat k r → E} (hf : SS k r f) (hg : g ∈ B.GV k r) (he : ∀ i, B.inLie k r (e i))
    (hX : B.inLie k r X) (hXe : X = ∑ i, c i • e i) :
    D b X f g = ∑ i, c i • D b (e i) f g := by
  obtain ⟨U, f', hU, hgU, hd, hfe⟩ := ss_rep hf hg
  rw [D_eq_fderiv hU hgU hg hfe hd hX, hXe, vel_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, D_eq_fderiv hU hgU hg hfe hd (he i)]
end PI.ComplexConjugateDerivative
