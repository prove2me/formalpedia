-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.unitary_locScal_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:09.064246+00:00
-- url     : https://prove2.me/submissions/03494a5c-d921-48b6-8cb4-957fa657f049

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobal
import Theorems.hex_94.hex_af.Thm_GlobalTheory_LevNorm_PlaceSys_gU_glO
import Theorems.hex_3d.hex_c7.Thm_GlobalTheory_LevNorm_PlaceSys_gU_scal_conj
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_LevNorm_PlaceSys_gU_ind
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.LevNorm GlobalTheory.LevNorm.PlaceSys
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution : ∀ {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q} (Z : PlaceSys A S P k r) (σ : A →+* A), (∀ a, σ (σ a) = a) → (∀ a ∈ S, σ a ∈ S) → ∀ (n : ℕ) (G : GL (Fin n) S) (m : GL (Fin n) A), m ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) → (∀ Q, IsScal (Z.O Q) (bc (Z.p Q) m) ∨ ∃ Q', σ (Z.e Q') = Z.e Q ∧ IsScal (Z.O Q') (bc (Z.p Q') m)) → ∃ (z : A) (x : GL (Fin n) S), z * σ z = 1 ∧ (m : Matrix (Fin n) (Fin n) A) = z • ((bc S.subtype x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) := by
  intro A _ S P k _ r Z σ hσ hS n G m hm hloc
  have hscal : ∀ Q, IsScal (Z.O Q) (bc (Z.p Q) m) := fun Q => by
    rcases hloc Q with h | ⟨Q', hQ', h⟩
    · exact h
    · obtain ⟨s, hs, hsO⟩ := Z.exists_conj hS hQ'
      obtain ⟨c, x, hc⟩ := h
      obtain ⟨y, hy⟩ := gU_scal_conj Z hs hsO G m hm c x hc
      have hsc : s c ≠ 0 := (map_ne_zero s).2 c.ne_zero
      exact ⟨(Units.mk0 _ hsc)⁻¹, y, by rw [Units.val_inv_eq_inv_val, Units.val_mk0]; exact hy⟩
  have hfin : {Q | ¬ ∃ y : GL (Fin n) (Z.O Q), bc (Z.O Q).subtype y = bc (Z.p Q) m}.Finite := by
    refine (Set.finite_iUnion (fun ij : Fin n × Fin n => (Z.fin ((m : Matrix (Fin n) (Fin n) A) ij.1 ij.2)).union
      (Z.fin (((m⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ij.1 ij.2)))).subset ?_
    intro Q hQ
    by_contra hc
    apply hQ
    have h1 : ∀ i j, Z.p Q ((m : Matrix (Fin n) (Fin n) A) i j) ∈ Z.O Q := fun i j =>
      by_contra fun h => hc (Set.mem_iUnion.2 ⟨(i, j), Or.inl h⟩)
    have h2 : ∀ i j, Z.p Q (((m⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) i j) ∈ Z.O Q := fun i j =>
      by_contra fun h => hc (Set.mem_iUnion.2 ⟨(i, j), Or.inr h⟩)
    obtain ⟨y, hy⟩ := gU_glO _ ((Z.p Q).mapMatrix (m : Matrix (Fin n) (Fin n) A))
      ((Z.p Q).mapMatrix ((m⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) h1 h2
      (by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
    exact ⟨y, Units.ext hy⟩
  exact gU_ind Z hσ hS G hfin.toFinset m hm hscal fun Q hQ => by
    by_contra h
    exact hQ (hfin.mem_toFinset.2 h)
end GlobalTheory.LevNorm.PlaceSys
