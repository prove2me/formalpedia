-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Model.hEquiv_of_isQIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:43:15.350657+00:00
-- url     : https://prove2.me/submissions/a9f2f3ac-4860-429c-a7e3-77d9c207df4d

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_06.hex_63.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy1
import Definitions.hex_b6.hex_f7.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy2
import Theorems.hex_c2.hex_13.Thm_WeilConjectures_TraceFormula_Model_Cx_exists_lift
import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
import Theorems.hex_8a.hex_57.Thm_WeilConjectures_TraceFormula_Model_htpic_of_htp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Model.hEquiv_of_isQIso`

The Stacks Project, Derived Categories, Lemma 13.19.8 (Tag 064B). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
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

lemma lin_mat (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (x : C.toCx.X i) :
    lin (C := C) (D := D) (mat g) i x = g i x :=
  LinearMap.toMatrix'_mulVec (g i) x

lemma mat_ext {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v ↦ by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

lemma isChain_lin {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) :
    Cx.IsChain C.toCx D.toCx (lin f) := fun i (x : Fin (r i) → R) ↦ by
  show f (i + 1) *ᵥ (C.d i *ᵥ x) = D.d i *ᵥ (f i *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf i]

lemma mat_mulVec (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) (i : ℕ) (v : Fin (r i) → R) :
    mat g i *ᵥ v = g i v :=
  LinearMap.toMatrix'_mulVec (g i) v

lemma isHom_mat {g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i} (hg : Cx.IsChain C.toCx D.toCx g) :
    IsHom C D (mat g) := fun i ↦ mat_ext fun v ↦ by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mat_mulVec, mat_mulVec]
  exact hg i v

lemma lin_one_apply (i : ℕ) (x : C.toCx.X i) :
    lin (C := C) (D := C) (fun j ↦ (1 : Matrix (Fin (r j)) (Fin (r j)) R)) i x = x :=
  Matrix.one_mulVec (x : Fin (r i) → R)

lemma lin_mul_apply {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R}
    {g : ∀ i, Matrix (Fin (r'' i)) (Fin (r' i)) R} (i : ℕ) (x : C.toCx.X i) :
    lin (C := C) (D := E) (fun i ↦ g i * f i) i x = lin (C := D) (D := E) g i
      (lin (C := C) (D := D) f i x) :=
  (Matrix.mulVec_mulVec (x : Fin (r i) → R) (g i) (f i)).symm

lemma toCx_bound {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    ∀ i, N < i → Subsingleton (C.toCx.X i) := fun i hi ↦ by
  change Subsingleton (Fin (r i) → R)
  rw [hr i hi]
  infer_instance

instance instProjectiveXToCx (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

/-- **Quasi-isomorphism ⇒ homotopy equivalence** (Stacks 064B) between bounded complexes of finite free modules. -/
theorem _root_.solution {N : ℕ} (hr : ∀ i, N < i → r i = 0) (hr' : ∀ i, N < i → r' i = 0)
    {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f)
    (hq : Cx.IsQIso C.toCx D.toCx (lin f)) : ∃ K : HEquiv C D, K.f = f := by
  have hfc := isChain_lin hf
  have hid : Cx.IsChain D.toCx D.toCx fun i ↦ (LinearMap.id : D.toCx.X i →ₗ[R] D.toCx.X i) :=
    fun _ _ ↦ rfl
  obtain ⟨g, hg, hfg⟩ := Cx.exists_lift (toCx_bound hr') hfc hq hid
  have hidq : Cx.IsQIso D.toCx D.toCx fun i ↦ (LinearMap.id : D.toCx.X i →ₗ[R] D.toCx.X i) :=
    Cx.isQIso_of_bijective hid fun i ↦ by
      have : (Cx.Hmap hid i : D.toCx.H i → D.toCx.H i) = id := funext fun x ↦ by
        obtain ⟨z, rfl⟩ := D.toCx.cls_surjective i x
        rfl
      rw [this]
      exact Function.bijective_id
  have hgq : Cx.IsQIso D.toCx C.toCx g :=
    Cx.IsQIso.of_comp_left hg hfc (hidq.of_htp hid (hg.comp hfc) hfg.symm) hq
  have hidC : Cx.IsChain C.toCx C.toCx fun i ↦ (LinearMap.id : C.toCx.X i →ₗ[R] C.toCx.X i) :=
    fun _ _ ↦ rfl
  obtain ⟨f', hf', hgf'⟩ := Cx.exists_lift (toCx_bound hr) hg hgq hidC
  have h1 : Cx.Htp C.toCx D.toCx (lin f) fun i ↦ (lin f i).comp ((g i).comp (f' i)) :=
    (hgf'.comp_left hfc).symm.congr (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have h2 : Cx.Htp C.toCx D.toCx (fun i ↦ ((lin f i).comp (g i)).comp (f' i)) f' :=
    (hfg.comp_right hf').congr (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hff' : Cx.Htp C.toCx D.toCx (lin f) f' := h1.trans (h2.congr (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
  have hgf : Cx.Htp C.toCx C.toCx (fun i ↦ (g i).comp (lin f i)) fun i ↦ LinearMap.id :=
    (hff'.comp_left hg).trans hgf'
  refine ⟨{ f := f, g := mat g, hf := hf, hg := isHom_mat hg, gf := ?_, fg := ?_ }, rfl⟩
  · refine htpic_of_htp (hgf.symm.congr (fun i x ↦ (lin_one_apply i x).symm) fun i x ↦ ?_)
    rw [lin_mul_apply, lin_mat]
    rfl
  · refine htpic_of_htp (hfg.symm.congr (fun i x ↦ (lin_one_apply i x).symm) fun i x ↦ ?_)
    rw [lin_mul_apply, lin_mat]
    rfl

end Mat

end WeilConjectures.TraceFormula.Model
