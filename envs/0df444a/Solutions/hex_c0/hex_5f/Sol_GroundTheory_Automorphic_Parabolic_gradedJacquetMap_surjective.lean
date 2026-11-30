-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.gradedJacquetMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:22:12.171931+00:00
-- url     : https://prove2.me/submissions/890b0b9e-688d-4987-9677-8746d756cf4f

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
import Theorems.hex_c0.hex_53.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_apply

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
theorem _root_.solution (hsurj : Function.Surjective (cellJacquetMap γ w σ hYo hCY)) :
    Function.Surjective (gradedJacquetMap γ w σ hYo hCY hYQ) := by
  intro φ
  obtain ⟨f, rfl⟩ := hsurj φ
  exact ⟨jacquetSupported γ σ Y f, gradedJacquetMap_apply σ hYo hCY hYQ f⟩
end GroundTheory.Automorphic.Parabolic
