-- Prove2me | solution 3 for GlobalTheory.HilbAff.basic_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:05:25.099884+00:00
-- url     : https://prove2.me/submissions/4b381e0f-f3e2-4bfb-95aa-22e229653172

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.HilbAff
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} {T : Scheme.{0}}
theorem solution {N : ℕ} (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N)
    (y : (functor A B r).obj (op T)) :
    Basic A B e σ y ↔ ∀ U : T.affineOpens, Function.Bijective (coord A B e σ y U) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold T.affineOpens; try unfold Function.Bijective; try unfold coord; first | tauto | simp_all | grind | aesop)
