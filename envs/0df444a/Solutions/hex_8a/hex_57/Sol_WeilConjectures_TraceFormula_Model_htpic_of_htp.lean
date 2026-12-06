-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.htpic_of_htp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:42:18.234072+00:00
-- url     : https://prove2.me/submissions/15fddb52-5c83-4896-b343-547b20b85b75

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.htpic_of_htp`

Elementary (homotopies of maps between finite free modules are homotopies of their matrices); no published statement was used. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

lemma mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v ↦ by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

/-- A homotopy between the linear maps `lin f` and `lin g` is a homotopy of matrices between `f` and `g`. -/
theorem _root_.solution {f g : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    (h : Cx.Htp C.toCx D.toCx (lin f) (lin g)) : Htpic C D f g := by
  obtain ⟨s, hs⟩ := h
  let s' : ∀ i, (Fin (r (i + 1)) → R) →ₗ[R] (Fin (r' i) → R) := s
  refine ⟨fun i ↦ LinearMap.toMatrix' (s' i), fun i ↦ mat_ext fun v ↦ ?_⟩
  have h1 : g i *ᵥ v = f i *ᵥ v + @id (Fin (r' i) → R) (Cx.hc C.toCx D.toCx s i v) := hs i v
  rw [Matrix.add_mulVec, h1]
  congr 1
  cases i with
  | zero =>
    have h2 : @id (Fin (r' 0) → R) (Cx.hc C.toCx D.toCx s 0 v) = s' 0 (C.d 0 *ᵥ v) := rfl
    rw [h2, hcorr, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  | succ i =>
    have h2 : @id (Fin (r' (i + 1)) → R) (Cx.hc C.toCx D.toCx s (i + 1) v) =
        D.d i *ᵥ s' i v + s' (i + 1) (C.d (i + 1) *ᵥ v) := rfl
    rw [h2, hcorr, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]

end Mat

end WeilConjectures.TraceFormula.Model
