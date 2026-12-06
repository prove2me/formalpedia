-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.htp_tildeU
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:42:21.221135+00:00
-- url     : https://prove2.me/submissions/9835d050-2834-425c-9c90-75d06e0a9f20

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.htp_tildeU`

Elementary (extension of scalars of homotopies along a surjective ring map); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R}

end Cx

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

variable (hσ : Function.Surjective σ)
include hσ

lemma exists_comp_eq {n : ℕ} (v : Fin n → A) : ∃ w : Fin n → R, σ ∘ w = v :=
  ⟨fun b ↦ (hσ (v b)).choose, funext fun b ↦ (hσ (v b)).choose_spec⟩

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

omit hσ in
lemma map_mulVec_comp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun j ↦ (RingHom.map_mulVec σ M w j).symm

end Tilde

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

variable {σ}

lemma tildeU_comp {n : ℕ} {M : Type w} [AddCommGroup M] [Module A M] (g : (Fin n → R) →ₛₗ[σ] M)
    (w : Fin n → R) : tildeU σ g (σ ∘ w) = g w := by
  have hw : w = ∑ b, w b • (Pi.single b 1 : Fin n → R) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, tildeU, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_smulₛₗ]
  rfl

variable (hσ : Function.Surjective σ)
include hσ

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

/-- Extension of scalars `tildeU` along a surjective `σ` preserves homotopies. -/
theorem _root_.solution {L : Cx.{0, w} A} {g g' : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (h : Cx.Htp C.toCx L g g') :
    Cx.Htp (C.map σ).toCx L (fun i ↦ tildeU σ (n := r i) (g i))
      fun i ↦ tildeU σ (n := r i) (g' i) := by
  obtain ⟨s₀, hs⟩ := h
  let s : ∀ i, (Fin (r (i + 1)) → R) →ₛₗ[σ] L.X i := s₀
  refine ⟨fun i ↦ tildeU σ (n := r (i + 1)) (s i), fun i v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := exists_comp_eq hσ v
  show tildeU σ (g' i) (σ ∘ w) = tildeU σ (g i) (σ ∘ w) +
    Cx.hc (C.map σ).toCx L (fun i ↦ tildeU σ (s i)) i (σ ∘ w)
  rw [tildeU_comp, tildeU_comp]
  refine (hs i w).trans ?_
  congr 1
  cases i with
  | zero =>
    show s 0 (C.d 0 *ᵥ w) = tildeU σ (s 0) ((C.d 0).map σ *ᵥ (σ ∘ w))
    rw [map_mulVec_comp, tildeU_comp]
  | succ i =>
    show L.d i (s i w) + s (i + 1) (C.d (i + 1) *ᵥ w) = L.d i (tildeU σ (s i) (σ ∘ w)) +
      tildeU σ (s (i + 1)) ((C.d (i + 1)).map σ *ᵥ (σ ∘ w))
    rw [map_mulVec_comp, tildeU_comp, tildeU_comp]

end Tilde

end WeilConjectures.TraceFormula.Univ
