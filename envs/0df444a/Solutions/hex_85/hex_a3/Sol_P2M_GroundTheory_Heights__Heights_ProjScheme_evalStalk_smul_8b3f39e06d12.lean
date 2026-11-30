-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_evalStalk_smul_8b3f39e06d12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:51.656896+00:00
-- url     : https://prove2.me/submissions/6d442a9b-1e7b-42fb-a7f1-643cc5e6672e

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
import Theorems.hex_2c.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_evalStalkProj_smul_24376c30d553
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
theorem _root_.solution {p : X.X} (h : IsOver ρ w (X.ι.base p)) {c : ℂ} (hc : c ≠ 0) :
    X.evalStalk (h.smul hc) = X.evalStalk h := by
  ext y
  obtain ⟨z, rfl⟩ := X.ι.stalkMap_surjective p y
  rw [evalStalk_stalkMap, evalStalk_stalkMap]
  exact evalStalkProj_smul h hc z
end GroundTheory.Heights₂.Heights.ProjScheme
