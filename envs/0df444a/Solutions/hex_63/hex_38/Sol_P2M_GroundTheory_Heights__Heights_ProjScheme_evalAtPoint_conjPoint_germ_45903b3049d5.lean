-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_evalAtPoint_conjPoint_germ_45903b3049d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:52:05.345419+00:00
-- url     : https://prove2.me/submissions/da72c5a7-e604-4f66-b079-69c1142f892d

import Mathlib
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Definitions.hex_77.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FinrankFibreAtOfIsInvertibleSheaf
import Definitions.hex_f6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexFibre
import Theorems.hex_9c.hex_22.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_point_conjPoint_26b8e7f40916
import Theorems.hex_3f.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_exists_rep_conj_2c23e969a522
import Theorems.hex_30.hex_56.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_eq_conj_4fd65593d4c2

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
theorem _root_.solution (x : X.complexPoints ρ) {U : X.X.Opens} (hx : X.point x ∈ U)
    (hx' : X.point (X.conjPoint ρ x) ∈ U) (f : ringOn X.X U) :
    X.evalAtPoint (X.conjPoint ρ x) (germR hx' f) = starRingEnd ℂ (X.evalAtPoint x (germR hx f)) := by
  obtain ⟨c, hc⟩ := exists_rep_conj x.1
  have key : ∀ (q : X.X) (e : q = X.point x)
      (h' : IsOver ((starRingEnd ℂ).comp ρ) (CP.conj x.1).rep (X.ι.base q)) (hq : q ∈ U),
      X.evalStalk h' (germR hq f) = starRingEnd ℂ (X.evalAtPoint x (germR hx f)) := by
    intro q e h' hq
    subst e
    rw [X.evalStalk_eq_conj c hc (X.isOver_point x) h']
    rfl
  exact key _ (X.point_conjPoint x) (X.isOver_point _) hx'
end GroundTheory.Heights₂.Heights.ProjScheme
