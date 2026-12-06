-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.exists_freeModelU
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:43:17.611252+00:00
-- url     : https://prove2.me/submissions/76a9ea96-81a5-49b4-9233-1368df005340

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_09.hex_9c.Thm_Module_exists_projective_complex_quasiIso_of_flat_complex
import Theorems.hex_01.hex_f0.Thm_WeilConjectures_TraceFormula_Minimal_minimalModelHyp
import Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
import Theorems.hex_8e.hex_2a.Thm_WeilConjectures_TraceFormula_Model_rk_eq_zero_of_minimal
import Theorems.hex_ea.hex_ec.Thm_WeilConjectures_TraceFormula_Univ_Cx_IsQIso_transfer
import Theorems.hex_3c.hex_cd.Thm_WeilConjectures_TraceFormula_Univ_finite_H_upCx

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.exists_freeModelU`

SGA 4½, Rapport sur la formule des traces, 4.11 (bounded complexes of finite free ℤ/ℓ^{ν+1}-modules), and Nakayama's lemma (The Stacks Project, Algebra, Lemma 10.20.1, Tag 00DV). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

namespace WeilConjectures.TraceFormula.Model

universe u u' u'' v v' v''

attribute [instance] Cx.acg Cx.mod

namespace Cx

section QIso

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {E : Cx.{u, v''} R}

variable {f : ∀ i, C.X i →ₗ[R] D.X i}

lemma IsQIso.comp {k : ∀ i, D.X i →ₗ[R] E.X i} (hf : IsChain C D f) (hk : IsChain D E k)
    (hq : IsQIso C D f) (hq' : IsQIso D E k) : IsQIso C E fun i ↦ (k i).comp (f i) :=
  isQIso_of_bijective (hf.comp hk) fun i ↦ by
    have : (Hmap (hf.comp hk) i : C.H i → E.H i) = Hmap hk i ∘ Hmap hf i :=
      funext (Hmap_comp_apply hf hk i)
    rw [this]
    exact (hq'.bijective_Hmap hk i).comp (hq.bijective_Hmap hf i)

variable {L : Cx.{u, v''} R} {w : ∀ i, D.X i →ₗ[R] L.X i}

end QIso

end Cx

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

lemma isChain_lin {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) :
    Cx.IsChain C.toCx D.toCx (lin f) := fun i (x : Fin (r i) → R) ↦ by
  show f (i + 1) *ᵥ (C.d i *ᵥ x) = D.d i *ᵥ (f i *ᵥ x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf i]

/-- The cohomology of a matrix complex (`Hhom`) is its concrete cohomology (`Cx.Hmap`). -/
lemma Hhom_eq_Hmap {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) (i : ℕ)
    (x : C.H i) : Hhom hf i x = Cx.Hmap (isChain_lin hf) i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

lemma isQIso_of_hEquiv (K : HEquiv C D) : Cx.IsQIso C.toCx D.toCx (lin K.f) :=
  Cx.isQIso_of_bijective (isChain_lin K.hf) fun i ↦ by
    have : (Cx.Hmap (isChain_lin K.hf) i : C.toCx.H i → D.toCx.H i) = K.Hiso i :=
      funext fun x ↦ (Hhom_eq_Hmap K.hf i x).symm
    rw [this]
    exact (K.Hiso i).bijective

end Mat

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

namespace Cx

universe u v v'

variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R}

end Cx

section Local

variable {ℓ : ℕ} [Fact ℓ.Prime] (ν : ℕ)

instance fact_one_lt_pow : Fact (1 < ℓ ^ (ν + 1)) :=
  ⟨Nat.one_lt_pow (Nat.succ_ne_zero ν) (Fact.out : ℓ.Prime).one_lt⟩

instance isLocalRing_zmod : IsLocalRing (ZMod (ℓ ^ (ν + 1))) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    by_cases h : resZ ν a = 0
    · right
      refine isUnit_of_resZ_ne_zero ?_
      rw [map_sub, map_one, h, sub_zero]
      exact one_ne_zero
    · exact Or.inl (isUnit_of_resZ_ne_zero h)

end Local

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Transfer

variable {R : Type u} [CommRing R] {S : Type u'} [CommRing S]
  {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {C' : Cx.{u', w} S} {D' : Cx.{u', w'} S}
  {f : ∀ i, C.X i →ₗ[R] D.X i} {f' : ∀ i, C'.X i →ₗ[S] D'.X i}
  (eC : ∀ i, C.X i ≃+ C'.X i) (eD : ∀ i, D.X i ≃+ D'.X i)
  (hC : ∀ i x, eC (i + 1) (C.d i x) = C'.d i (eC i x))
  (hD : ∀ i y, eD (i + 1) (D.d i y) = D'.d i (eD i y))
  (hf : ∀ i x, eD i (f i x) = f' i (eC i x))
include hC hD hf

/-- Transport of a morphism of complexes. -/
theorem Cx.IsChain.transfer (h : Cx.IsChain C D f) : Cx.IsChain C' D' f' := fun i x' ↦ by
  obtain ⟨x, rfl⟩ := (eC i).surjective x'
  rw [← hC, ← hf, ← hf, h i x, hD]

end Transfer

section Up

variable {R : Type} [CommRing R]

instance upCx_flat (L : Cx.{0, w} R) [h : ∀ i, Module.Flat R (L.X i)] (i : ℕ) :
    Module.Flat (ULift.{w} R) ((upCx L).X i) :=
  (Module.Flat.ulift_left_iff (R := R) (M := L.X i)).mpr (h i)

end Up

end WeilConjectures.TraceFormula.Univ

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal

universe w

variable {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ}

instance isLocalRing_ulift_zmod : IsLocalRing (ULift.{w} (ZMod (ℓ ^ (ν + 1)))) :=
  (ULift.ringEquiv : ULift.{w} (ZMod (ℓ ^ (ν + 1))) ≃+* _).symm.isLocalRing

instance isNoetherianRing_ulift_zmod : IsNoetherianRing (ULift.{w} (ZMod (ℓ ^ (ν + 1)))) :=
  isNoetherianRing_of_ringEquiv (ZMod (ℓ ^ (ν + 1))) ULift.ringEquiv.symm

/-- **Bounded free model** (SGA 4½, Rapport 4.11) of a bounded flat complex with finite cohomology vanishing beyond
`N`, for terms in `Type w`; the ranks vanish beyond `N` by Nakayama. -/
theorem _root_.solution (L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1))))
    [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1))) (L.X i)] {M : ℕ}
    (hL : ∀ i, M < i → Subsingleton (L.X i)) (hfin : ∀ i, Finite (L.H i)) {N : ℕ}
    (hvan : ∀ i, N < i → Subsingleton (L.H i)) :
    ∃ (r : ℕ → ℕ) (C : MatCx (ZMod (ℓ ^ (ν + 1))) r)
      (u : ∀ i, C.toCx.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i),
      (∀ i, N < i → r i = 0) ∧ Cx.IsChain C.toCx L u ∧ Cx.IsQIso C.toCx L u := by
  let R := ZMod (ℓ ^ (ν + 1))
  let R' := ULift.{w} R
  let eR : R' ≃+* R := ULift.ringEquiv
  let Lc : Cx.{w, w} R' := upCx L
  have hfin0 : Module.Finite R' (LinearMap.ker (Lc.d 0)) := by
    have : Finite (LinearMap.ker (Lc.d 0)) := by
      refine Finite.of_injective (fun z : LinearMap.ker (Lc.d 0) ↦
        L.cls (⟨z.1, z.2⟩ : L.cyc 0)) fun z w h ↦ ?_
      have h' := (L.cls_eq_cls_iff (i := 0) ⟨z.1, z.2⟩ ⟨w.1, w.2⟩).mp h
      rw [L.bd_zero, Submodule.mem_bot, sub_eq_zero] at h'
      exact Subtype.ext h'
    exact Module.Finite.of_finite
  have hfin' : ∀ i, Module.Finite R'
      (LinearMap.ker (Lc.d (i + 1)) ⧸
        (LinearMap.range (Lc.d i)).comap (LinearMap.ker (Lc.d (i + 1))).subtype) := fun i ↦ by
    have : Finite (Lc.H (i + 1)) := finite_H_upCx L (i + 1) (hfin (i + 1))
    exact Module.Finite.of_finite (M := Lc.H (i + 1))
  obtain ⟨K, i₁, i₂, i₃, i₄, δ, hδ, hKb, φ, hφ, h0i, h0s, hi, hs⟩ :=
    Module.exists_projective_complex_quasiIso_of_flat_complex R' Lc.X Lc.d Lc.d_d M
      hL hfin0 hfin'
  let K' : Cx.{w, w} R' := { X := K, acg := i₁, mod := i₂, d := δ, d_d := hδ }
  have : ∀ i, Module.Finite R' (K'.X i) := i₃
  have : ∀ i, Module.Projective R' (K'.X i) := i₄
  have hφc : Cx.IsChain K' Lc φ := fun i x ↦ (LinearMap.congr_fun (hφ i) x).symm
  have hφq : Cx.IsQIso K' Lc φ := ⟨h0i, h0s, hi, hs⟩
  have hfree : ∀ i, Module.Free R' (K'.X i) := fun i ↦ Module.free_of_flat_of_isLocalRing
  let r : ℕ → ℕ := fun i ↦ Module.finrank R' (K'.X i)
  let b : ∀ i, Module.Basis (Fin (r i)) R' (K'.X i) := fun i ↦ Module.finBasis R' (K'.X i)
  let T : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R' := fun i ↦
    LinearMap.toMatrix (b i) (b (i + 1)) (K'.d i)
  let C0 : MatCx R r :=
    { d := fun i ↦ (T i).map (eR : R' →+* R)
      d_d := fun i ↦ by
        rw [← Matrix.map_mul]
        change (LinearMap.toMatrix (b (i + 1)) (b (i + 1 + 1)) (K'.d (i + 1)) *
          LinearMap.toMatrix (b i) (b (i + 1)) (K'.d i)).map _ = 0
        rw [← LinearMap.toMatrix_comp, K'.d_d, map_zero, Matrix.map_zero _ (map_zero _)] }
  let eC : ∀ i, K'.X i ≃+ C0.toCx.X i := fun i ↦ (b i).equivFun.toAddEquiv.trans (downPi (r i))
  have heC : ∀ i (x : K'.X i), eC (i + 1) (K'.d i x) = C0.toCx.d i (eC i x) := fun i x ↦ by
    funext j
    change ((b (i + 1)).repr (K'.d i x) j).down =
      ((T i).map (eR : R' →+* R) *ᵥ fun k ↦ ((b i).repr x k).down) j
    rw [← LinearMap.toMatrix_mulVec_repr (b i) (b (i + 1)) (K'.d i) x]
    exact RingHom.map_mulVec (eR : R' →+* R) (T i) _ j
  let u0 : ∀ i, (Fin (r i) → R) →ₗ[R] L.X i := fun i ↦
    { toFun := fun v ↦ φ i ((b i).equivFun.symm ((downPi.{w} (r i)).symm v))
      map_add' := fun v v' ↦ by rw [map_add, map_add, map_add]; rfl
      map_smul' := fun c v ↦ by
        change φ i ((b i).equivFun.symm ((ULift.up c : R') • (downPi.{w} (r i)).symm v)) = _
        rw [map_smul, map_smul]
        rfl }
  have hfu : ∀ i (x : K'.X i), (AddEquiv.refl (L.X i)) (φ i x) = u0 i (eC i x) := fun i x ↦ by
    change φ i x = φ i ((b i).equivFun.symm ((downPi.{w} (r i)).symm
      (downPi (r i) ((b i).equivFun x))))
    rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hu0 : Cx.IsChain C0.toCx L u0 :=
    Cx.IsChain.transfer (C := K') (D := Lc) (C' := C0.toCx) (D' := L) eC
      (fun i ↦ AddEquiv.refl _) heC (fun _ _ ↦ rfl) hfu hφc
  have hq0 : Cx.IsQIso C0.toCx L u0 :=
    Cx.IsQIso.transfer (C := K') (D := Lc) (C' := C0.toCx) (D' := L) eC
      (fun i ↦ AddEquiv.refl _) heC (fun _ _ ↦ rfl) hfu hφq
  have hr0 : ∀ i, M < i → r i = 0 := fun i hi ↦ by
    have := hKb i hi
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨MM⟩ := minimalModelHyp (ℓ := ℓ) ν M r C0 hr0
  let u : ∀ i, MM.M.toCx.X i →ₗ[R] L.X i := fun i ↦ (u0 i).comp (lin (D := C0) MM.H.f i)
  have hu : Cx.IsChain MM.M.toCx L u := (isChain_lin MM.H.hf).comp hu0
  have hq : Cx.IsQIso MM.M.toCx L u :=
    Cx.IsQIso.comp (isChain_lin MM.H.hf) hu0 (isQIso_of_hEquiv MM.H) hq0
  refine ⟨MM.r', MM.M, u, ?_, hu, hq⟩
  refine rk_eq_zero_of_minimal MM.min MM.r'_eq_zero fun i hi ↦ ?_
  have := hvan i hi
  exact (hq.bijective_Hmap hu i).1.subsingleton

end WeilConjectures.TraceFormula.Univ
