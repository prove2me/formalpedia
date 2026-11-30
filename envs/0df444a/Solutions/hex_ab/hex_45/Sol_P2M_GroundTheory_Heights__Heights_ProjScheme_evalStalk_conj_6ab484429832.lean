-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_conj_6ab484429832
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:21.888225+00:00
-- url     : https://prove2.me/submissions/28e434f6-720f-4a7d-9e42-bacd9573ba21

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Theorems.hex_9c.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_evalStalkProj_conj_7f8fb471ec91
import Theorems.hex_fa.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_stalkMap_577ce048f7e3
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
open GroundTheory.Heights₂.Heights.ProjScheme
variable (X : ProjScheme A N)
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution {p : X.X} (h : IsOver ρ w (X.ι.base p)) :
    X.evalStalk h.conj = (starRingEnd ℂ).comp (X.evalStalk h) := by
  ext y
  obtain ⟨z, rfl⟩ := X.ι.stalkMap_surjective p y
  rw [evalStalk_stalkMap, RingHom.comp_apply, evalStalk_stalkMap]
  exact evalStalkProj_conj h z
end GroundTheory.Heights₂.Heights.ProjScheme
