-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.gl_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:53:21.40429+00:00
-- url     : https://prove2.me/submissions/9e77cd41-8161-4e3a-b88b-4f829d63692f

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution {n : ℕ} {x : GL (Fin n) A} (h : ∀ Q, ∃ y : GL (Fin n) (Z.O Q), bc (Z.O Q).subtype y = bc (Z.p Q) x) :
    ∃ y : GL (Fin n) S, bc S.subtype y = x := by
  have key : ∀ {x : GL (Fin n) A}, (∀ Q, ∃ y : GL (Fin n) (Z.O Q), bc (Z.O Q).subtype y = bc (Z.p Q) x) →
      ∀ i j, (x : Matrix (Fin n) (Fin n) A) i j ∈ S := fun {x} h i j => (Z.int _).2 fun Q => by
    obtain ⟨y, hy⟩ := h Q
    have := congrArg (fun g : GL (Fin n) (Z.K Q) => (g : Matrix (Fin n) (Fin n) (Z.K Q)) i j) hy
    exact (show _ = Z.p Q _ from this) ▸ ((y : Matrix (Fin n) (Fin n) (Z.O Q)) i j).2
  have h1 := key h
  have h2 := key (x := x⁻¹) fun Q => by
    obtain ⟨y, hy⟩ := h Q
    exact ⟨y⁻¹, by rw [map_inv, map_inv, hy]⟩
  have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) S => M.map S.subtype := Matrix.map_injective S.subtype_injective
  refine ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩, inj ?_, inj ?_⟩, Units.ext rfl⟩
  · show Matrix.map _ S.subtype = Matrix.map _ S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact x.mul_inv
  · show Matrix.map _ S.subtype = Matrix.map _ S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact x.inv_mul
end GlobalTheory.LevNorm.PlaceSys
