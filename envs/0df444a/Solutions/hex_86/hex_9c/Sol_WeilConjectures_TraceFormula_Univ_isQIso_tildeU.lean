-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.isQIso_tildeU
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T15:43:18.78632+00:00
-- url     : https://prove2.me/submissions/848acd26-bada-421e-b342-c459f286676f

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Theorems.hex_52.hex_4d.Thm_Module_quasiIso_baseChange_of_quasiIso_of_flat
import Theorems.hex_ea.hex_ec.Thm_WeilConjectures_TraceFormula_Univ_Cx_IsQIso_transfer
import Theorems.hex_80.hex_3f.Thm_WeilConjectures_TraceFormula_Univ_bcMapU_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.isQIso_tildeU`

The Stacks Project, More on Algebra, Lemma 15.60.7 (Tag 064K) and Lemma 15.60.12 (Tag 064L). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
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

variable {r r' : ℕ → ℕ} {C : MatCx R r} {D : MatCx R r'}

omit hσ in
lemma map_mulVec_comp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun j ↦ (RingHom.map_mulVec σ M w j).symm

end Tilde

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

instance instProjectiveXToCx (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

end Mat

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

end Tilde

section BaseChange

variable {R : Type u} {A : Type u'} [CommRing R] [CommRing A] (σ : R →+* A)

lemma bcMapU_tmul {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module A N] (g : M →ₛₗ[σ] N) (a : A) (x : M) :
    letI := σ.toAlgebra; bcMapU σ g (a ⊗ₜ x) = a • g x := rfl

variable {σ}

end BaseChange

section QIso

variable {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A}

/-- **Base change of a quasi-isomorphism** (Stacks 064K, 064L) for terms in `Type w`: bounded flat complexes are
K-flat, so `A ⊗[R] -` preserves the quasi-isomorphism `u`. -/
theorem _root_.solution (hσ : Function.Surjective σ) {c : R} (hc : σ c = 0)
    {r : ℕ → ℕ} {C : MatCx R r} {M : ℕ} (hr : ∀ i, M < i → r i = 0)
    {L₁ : Cx.{0, w} R} [∀ i, Module.Flat R (L₁.X i)] (hL₁ : ∀ i, M < i → Subsingleton (L₁.X i))
    {L₀ : Cx.{0, w} A} {u : ∀ i, (Fin (r i) → R) →ₗ[R] L₁.X i} (hu : Cx.IsChain C.toCx L₁ u)
    (hq : Cx.IsQIso C.toCx L₁ u) {ρ : ∀ i, L₁.X i →ₛₗ[σ] L₀.X i} (hρ : Cx.IsChain L₁ L₀ ρ)
    (hs : ∀ i, Function.Surjective (ρ i)) (hk : ∀ i x, ρ i x = 0 → ∃ y, x = c • y) :
    Cx.IsQIso (C.map σ).toCx L₀ fun i ↦ tildeU σ (n := r i) ((ρ i).comp (u i)) := by
  let eR : ULift.{w} R ≃+* R := ULift.ringEquiv
  let eA : ULift.{w} A ≃+* A := ULift.ringEquiv
  let σ' : ULift.{w} R →+* ULift.{w} A := (eA.symm : A →+* ULift.{w} A).comp (σ.comp eR)
  have hσ' : Function.Surjective σ' := fun a ↦ by
    obtain ⟨b, hb⟩ := hσ a.down
    exact ⟨ULift.up b, congrArg ULift.up hb⟩
  have hc' : σ' (ULift.up c) = 0 := congrArg ULift.up hc
  let _ := σ'.toAlgebra
  let Cu : MatCx (ULift.{w} R) r := C.map (eR.symm : R →+* ULift.{w} R)
  let Kc : Cx.{w, w} (ULift.{w} R) := Cu.toCx
  let Lc : Cx.{w, w} (ULift.{w} R) := upCx L₁
  let φ0 : ∀ i, (Fin (r i) → ULift.{w} R) →ₗ[ULift.{w} R] L₁.X i := fun i ↦
    { toFun := fun v ↦ u i (downPi (r i) v)
      map_add' := fun v v' ↦ by rw [map_add, map_add]
      map_smul' := fun a v ↦ (u i).map_smul a.down (downPi (r i) v) }
  let φ : ∀ i, Kc.X i →ₗ[ULift.{w} R] Lc.X i := φ0
  have heC : ∀ i (x : C.toCx.X i), (downPi (r (i + 1))).symm (C.toCx.d i x) =
      Kc.d i ((downPi (r i)).symm x) := fun i x ↦ by
    funext j
    change ULift.up ((C.d i *ᵥ x) j) = ((C.d i).map (eR.symm : R →+* ULift.{w} R) *ᵥ
      fun k ↦ (eR.symm : R →+* ULift.{w} R) (x k)) j
    exact RingHom.map_mulVec (eR.symm : R →+* ULift.{w} R) (C.d i) x j
  have hφq : Cx.IsQIso Kc Lc φ :=
    Cx.IsQIso.transfer (C := C.toCx) (D := L₁) (C' := Kc) (D' := Lc)
      (fun i ↦ (downPi (r i)).symm) (fun i ↦ AddEquiv.refl _) heC (fun _ _ ↦ rfl)
      (fun i x ↦ congrArg (u i) ((downPi.{w} (r i)).apply_symm_apply x).symm) hq
  have hφc : Cx.IsChain Kc Lc φ :=
    Cx.IsChain.transfer (C := C.toCx) (D := L₁) (C' := Kc) (D' := Lc)
      (fun i ↦ (downPi (r i)).symm) (fun i ↦ AddEquiv.refl _) heC (fun _ _ ↦ rfl)
      (fun i x ↦ congrArg (u i) ((downPi.{w} (r i)).apply_symm_apply x).symm) hu
  have hK : ∀ i, M < i → Subsingleton (Kc.X i) := fun i hi ↦ by
    change Subsingleton (Fin (r i) → ULift.{w} R)
    rw [hr i hi]; infer_instance
  obtain ⟨h0i, h0s, hi, hs'⟩ := Module.quasiIso_baseChange_of_quasiIso_of_flat (ULift.{w} R)
    Kc.X Kc.d Kc.d_d Lc.X Lc.d Lc.d_d M hK hL₁ φ
    (fun i ↦ LinearMap.ext fun x ↦ (hφc i x).symm) hφq.inj0 hφq.surj0 hφq.inj hφq.surj
    (ULift.{w} A)
  let KA : Cx.{w, w} (ULift.{w} A) :=
    { X := fun i ↦ ULift.{w} A ⊗[ULift.{w} R] Kc.X i
      d := fun i ↦ (Kc.d i).baseChange (ULift.{w} A)
      d_d := fun i ↦ by rw [← LinearMap.baseChange_comp, Kc.d_d, LinearMap.baseChange_zero] }
  let LA : Cx.{w, w} (ULift.{w} A) :=
    { X := fun i ↦ ULift.{w} A ⊗[ULift.{w} R] Lc.X i
      d := fun i ↦ (Lc.d i).baseChange (ULift.{w} A)
      d_d := fun i ↦ by rw [← LinearMap.baseChange_comp, Lc.d_d, LinearMap.baseChange_zero] }
  let φA : ∀ i, KA.X i →ₗ[ULift.{w} A] LA.X i := fun i ↦ (φ i).baseChange (ULift.{w} A)
  have hqA : Cx.IsQIso KA LA φA := ⟨h0i, h0s, hi, hs'⟩
  let eK : ∀ i, KA.X i ≃+ (C.map σ).toCx.X i := fun i ↦
    (piScalarRight (ULift.{w} R) (ULift.{w} A) (ULift.{w} A) (Fin (r i))).toAddEquiv.trans
      (downPi (r i))
  have eK_tmul : ∀ i (a : ULift.{w} A) (v : Kc.X i),
      eK i (a ⊗ₜ v) = a.down • (σ ∘ downPi (r i) v) := fun i a v ↦ by
    funext j
    change (σ' (v j) * a).down = a.down * σ (v j).down
    exact mul_comm _ _
  have heK : ∀ i (t : KA.X i), eK (i + 1) (KA.d i t) = (C.map σ).toCx.d i (eK i t) := fun i t ↦ by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact (map_zero ((C.map σ).toCx.d i)).symm
    | tmul a v =>
      change eK (i + 1) (a ⊗ₜ (Kc.d i v)) = (C.d i).map σ *ᵥ eK i (a ⊗ₜ v)
      rw [eK_tmul, eK_tmul, Matrix.mulVec_smul]
      congr 1
      funext j
      change σ ((Cu.d i *ᵥ v) j).down = ((C.d i).map σ *ᵥ (σ ∘ downPi (r i) v)) j
      rw [map_mulVec_comp]
      change σ ((Cu.d i *ᵥ v) j).down = σ ((C.d i *ᵥ downPi (r i) v) j)
      congr 1
      have := RingHom.map_mulVec (eR : ULift.{w} R →+* R) (Cu.d i) v j
      refine this.trans ?_
      congr 1
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  let ρ' : ∀ i, Lc.X i →ₛₗ[σ'] L₀.X i := fun i ↦
    { toFun := ρ i
      map_add' := (ρ i).map_add
      map_smul' := fun a x ↦ (ρ i).map_smulₛₗ a.down x }
  have hbc : ∀ i, Function.Bijective (bcMapU σ' (ρ' i)) := fun i ↦
    bcMapU_bijective hσ' hc' (ρ' i) (hs i) fun x hx ↦ hk i x hx
  let eL : ∀ i, LA.X i ≃+ L₀.X i := fun i ↦ (AddEquiv.ofBijective _ (hbc i))
  have heL : ∀ i (t : LA.X i), eL (i + 1) (LA.d i t) = L₀.d i (eL i t) := fun i t ↦ by
    change bcMapU σ' (ρ' (i + 1)) ((Lc.d i).baseChange _ t) = L₀.d i (bcMapU σ' (ρ' i) t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, bcMapU_tmul, bcMapU_tmul]
      change a.down • ρ (i + 1) (L₁.d i x) = L₀.d i (a.down • ρ i x)
      rw [map_smul, hρ i x]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hsq : ∀ i (t : KA.X i), eL i (φA i t) =
      tildeU σ (n := r i) ((ρ i).comp (u i)) (eK i t) := fun i t ↦ by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (map_zero (tildeU σ (n := r i) ((ρ i).comp (u i)))).symm
    | tmul a v =>
      change bcMapU σ' (ρ' i) (a ⊗ₜ φ i v) = _
      rw [bcMapU_tmul, eK_tmul, map_smul, tildeU_comp]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add]
      exact (map_add (tildeU σ (n := r i) ((ρ i).comp (u i))) _ _).symm
  exact Cx.IsQIso.transfer (C := KA) (D := LA) eK eL heK heL hsq hqA

end QIso

end WeilConjectures.TraceFormula.Univ
