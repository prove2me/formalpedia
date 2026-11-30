-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_point_conjPoint_26b8e7f40916
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:35.228072+00:00
-- url     : https://prove2.me/submissions/d53269ab-a066-40b4-9878-16f8fe3405d3

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
import Theorems.hex_b8.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme___injective_d54df80208b2
import Theorems.hex_0e.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_projPoint_conj_12ff8c9bed04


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N) {ρ : A →+* ℂ}
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (x : X.complexPoints ρ) : X.point (X.conjPoint ρ x) = X.point x := by
  apply X.ι_injective
  rw [ι_point, ι_point]
  exact projPoint_conj ρ x.1
end GroundTheory.Heights₂.Heights.ProjScheme
