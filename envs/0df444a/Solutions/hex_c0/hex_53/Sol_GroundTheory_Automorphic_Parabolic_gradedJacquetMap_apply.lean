-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.gradedJacquetMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:03:31.729222+00:00
-- url     : https://prove2.me/submissions/c5bc06a5-a955-4fa0-977b-91b4dc776c4e

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (f : supportedIn σ Y) :
    gradedJacquetMap γ w σ hYo hCY hYQ (jacquetSupported γ σ Y f) =
      cellJacquetMap γ w σ hYo hCY f :=
  cellJacquetMap_eq_of_jacquetSupported_eq σ hYo hCY hYQ
    (Function.surjInv_eq (jacquetSupported_surjective σ Y) _)
end GroundTheory.Automorphic.Parabolic
