-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjScheme_conjPoint_conjPoint_f252c8900b82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:06.090861+00:00
-- url     : https://prove2.me/submissions/ca2e88ad-92d3-41a9-b5aa-dd143ab6ea8b

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
import Definitions.hex_06.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPoints
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31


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
attribute [instance] ProjScheme.isClosedImmersion
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ}
variable (X : ProjScheme A N)
namespace GroundTheory.Heights₂.Heights.ProjScheme
theorem _root_.solution (ρ : A →+* ℂ) (x : X.complexPoints ρ) :
    ((X.conjPoint ((starRingEnd ℂ).comp ρ) (X.conjPoint ρ x)) : CP N) = x := CP.conj_conj x.1
end GroundTheory.Heights₂.Heights.ProjScheme
