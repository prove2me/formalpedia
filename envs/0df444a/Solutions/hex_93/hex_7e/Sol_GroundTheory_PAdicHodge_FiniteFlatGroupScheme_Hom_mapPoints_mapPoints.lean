-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_mapPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:09.363986+00:00
-- url     : https://prove2.me/submissions/df371330-5c5e-49fa-bb4d-fbf56e0ab336

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]
namespace GroundTheory.PAdicHodge.FiniteFlatGroupScheme
namespace Hom
theorem _root_.solution {G G' : FiniteFlatGroupScheme.{u, v} R} (φ : G ⟶ G')
    (f : A →ₐ[R] B) (x : G.Points A) :
    φ.mapPoints B (G.mapPoints f x) = G'.mapPoints f (φ.mapPoints A x) := rfl
end Hom
end GroundTheory.PAdicHodge.FiniteFlatGroupScheme
