-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Univ.quasiIsoModel_of_lamModelU
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T18:12:57.598409+00:00
-- url     : https://prove2.me/submissions/69fc1e66-d26b-4579-9a9b-9f900e8b2108

import Mathlib
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_e9.hex_9c.Def_WeilConjectures_TraceFormula_CorollaryLamModel
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel
import Theorems.hex_54.hex_90.Thm_WeilConjectures_TraceFormula_Assembly_finite_Hfin
import Theorems.hex_98.hex_3b.Thm_WeilConjectures_TraceFormula_Model_Cx_Hmap_eq_of_htp
import Theorems.hex_c2.hex_13.Thm_WeilConjectures_TraceFormula_Model_Cx_exists_lift
import Theorems.hex_28.hex_e2.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_exists_cmp
import Theorems.hex_ed.hex_d7.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_phi_cmp
import Theorems.hex_9a.hex_57.Thm_WeilConjectures_TraceFormula_Univ_exists_freeModelU

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Univ.quasiIsoModel_of_lamModelU`

P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11: the complexes $K_n$ are realized by bounded complexes of finite free $\mathbb Z/\ell^{n+1}$-modules with the reduction maps $K_n\otimes\mathbb Z/\ell^n\to K_{n-1}$ isomorphisms (by SGA 5 XV 3.3), pp. 96-97 (PDF pp. 101-102). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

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

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime]


variable {ℓ}

omit [Fact ℓ.Prime] in
lemma redZ_surjective (ν : ℕ) : Function.Surjective (redZ (ℓ := ℓ) ν) :=
  ZMod.ringHom_surjective _

variable {ν : ℕ} {L : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, 0} (ZMod (ℓ ^ (ν + 1 + 1)))} [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1 + 1))) (L₁.X i)]

end WeilConjectures.TraceFormula.Model

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal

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

/-- The cohomology of `MatCx` (`Hhom`) is the concrete cohomology (`Cx.Hmap`). -/
lemma Hhom_eq_Hmap {f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R} (hf : IsHom C D f) (i : ℕ)
    (x : C.H i) : Hhom hf i x = Cx.Hmap (isChain_lin hf) i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

lemma Hendo_eq_Hmap {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) (i : ℕ)
    (x : C.H i) : MatCx.Hendo hφ i x = Cx.Hmap (isChain_lin (C := C) (D := C) hφ) i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  rfl

lemma toCx_bound {N : ℕ} (hr : ∀ i, N < i → r i = 0) :
    ∀ i, N < i → Subsingleton (C.toCx.X i) := fun i hi ↦ by
  change Subsingleton (Fin (r i) → R)
  rw [hr i hi]
  infer_instance

instance instProjectiveXToCx (i : ℕ) : Module.Projective R (C.toCx.X i) :=
  inferInstanceAs (Module.Projective R (Fin (r i) → R))

end Mat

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

lemma isChain_tildeU {L : Cx.{0, w} A} {g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (hg : Cx.IsChain C.toCx L g) :
    Cx.IsChain (C.map σ).toCx L fun i ↦ tildeU σ (n := r i) (g i) := fun i v ↦ by
  obtain ⟨w, rfl⟩ := exists_comp_eq hσ v
  change tildeU σ (g (i + 1)) ((C.d i).map σ *ᵥ (σ ∘ w)) = L.d i (tildeU σ (g i) (σ ∘ w))
  rw [map_mulVec_comp, tildeU_comp, tildeU_comp]
  exact hg i w

lemma Hmap_tildeU {L : Cx.{0, w} A} {g : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (hg : Cx.IsChain C.toCx L g) (i : ℕ) (x : C.H i) :
    Cx.Hmap (isChain_tildeU hσ hg) i
      (MatCx.Hmap (C := C) (C' := C.map σ) (f := σ) (fun _ ↦ rfl) i x) = Cx.Hmap hg i x := by
  obtain ⟨z, rfl⟩ := C.cls_surjective i x
  exact congrArg L.cls (Subtype.ext (tildeU_comp (g i) (z : Fin (r i) → R)))

end Tilde

end WeilConjectures.TraceFormula.Univ

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Assembly WeilConjectures.TraceFormula.Lam

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma nonempty_levelModelU {ν : ℕ} (L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1))))
    [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1))) (L.X i)] {M : ℕ}
    (hL : ∀ i, M < i → Subsingleton (L.X i)) (hfin : ∀ i, Finite (L.H i)) {N : ℕ}
    (hvan : ∀ i, N < i → Subsingleton (L.H i)) : Nonempty (LevelModelU L N) := by
  obtain ⟨r, C, u, hr, hu, hq⟩ := exists_freeModelU L hL hfin hvan
  exact ⟨⟨r, C, u, hr, hu, hq⟩⟩

variable {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

omit [Fact ℓ.Prime] in
/-- Lift of an endomorphism of `L` to the free model. -/
lemma LevelModelU.exists_endo (P : LevelModelU L N)
    {F : ∀ i, L.X i →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i} (hF : Cx.IsChain L L F) :
    ∃ φ : ∀ i, Matrix (Fin (P.r i)) (Fin (P.r i)) (ZMod (ℓ ^ (ν + 1))), P.C.IsEndo φ ∧
      Cx.Htp P.C.toCx L (fun i ↦ (P.u i).comp (lin (C := P.C) (D := P.C) φ i))
        fun i ↦ (F i).comp (P.u i) := by
  obtain ⟨w, hw, hww⟩ := Cx.exists_lift (toCx_bound P.r_eq_zero) P.hu P.hq (P.hu.comp hF)
  refine ⟨mat w, isHom_mat hw, hww.congr (fun i x ↦ ?_) fun _ _ ↦ rfl⟩
  change P.u i (w i x) = P.u i (lin (C := P.C) (D := P.C) (mat w) i x)
  rw [lin_mat]

variable {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))}

omit [Fact ℓ.Prime] in
lemma LevelModelU.isChain_ut (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ) :
    Cx.IsChain (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L (P₁.ut ρ) :=
  isChain_tildeU (redZ_surjective ν) (P₁.hu.comp hρ)

section Assembly

variable (ℓ) {X : Scheme.{u}} {g : X ⟶ X}

/-- A compatible system of flat level models with terms in an arbitrary universe, with finite cohomology mod `ℓ` vanishing beyond `N`, gives a quasi-isomorphism model by matrix complexes. -/
theorem _root_.solution (Lm : LamModelU.{u, w} ℓ X g) (N : ℕ)
    (hfin : ∀ i, Finite (Hfin ℓ X 0 i)) (hvan : ∀ i, N < i → Subsingleton (Hfin ℓ X 0 i)) :
    Nonempty (QuasiIsoModel ℓ X g N) := by
  have := Lm.flat
  have hP : ∀ ν, Nonempty (LevelModelU (Lm.L ν) N) := fun ν ↦ by
    obtain ⟨M, hM⟩ := Lm.bound ν
    refine nonempty_levelModelU (Lm.L ν) hM (fun i ↦ ?_) fun i hi ↦ ?_
    · have := finite_Hfin ℓ X i (hfin i) ν
      exact Finite.of_equiv _ (Lm.e ν i).toEquiv
    · have := subsingleton_Hfin ℓ X i (hvan i hi) ν
      exact (Lm.e ν i).symm.toEquiv.subsingleton
  let P : ∀ ν, LevelModelU (Lm.L ν) N := fun ν ↦ Classical.choice (hP ν)
  have hφ := fun ν ↦ (P ν).exists_endo (Lm.F_chain ν)
  choose φ hφe hφu using hφ
  have hK := fun ν ↦ (P ν).exists_cmp (P (ν + 1)) (Lm.ρ_chain ν) (Lm.ρ_surj ν) (Lm.ρ_ker ν)
    (Lm.bound (ν + 1))
  choose K hKu using hK
  let Q : QuasiIsoSystem ℓ N :=
    { rk := fun ν ↦ (P ν).r
      rk_eq_zero := fun ν ↦ (P ν).r_eq_zero
      C := fun ν ↦ (P ν).C
      φ := φ
      φ_endo := hφe
      cmp := K
      φ_cmp := fun ν ↦ (P ν).phi_cmp (P (ν + 1)) (Lm.ρ_chain ν) (Lm.F_chain ν) (Lm.ρ_F ν)
        (hφe ν) (hφu ν) (hφe (ν + 1)) (hφu (ν + 1)) (K ν) (hKu ν) }
  let Hu : ∀ ν i, (P ν).C.toCx.H i ≃ₗ[ZMod (ℓ ^ (ν + 1))] (Lm.L ν).H i := fun ν i ↦
    (P ν).hq.Hequiv (P ν).hu i
  refine ⟨⟨Q, fun ν i ↦ (Lm.e ν i).trans (Hu ν i).symm.toAddEquiv, fun ν i x ↦ ?_,
    fun ν i x ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := (Hu (ν + 1) i).surjective (Lm.e (ν + 1) i x)
    have hy' : (Hu (ν + 1) i).symm (Lm.e (ν + 1) i x) = y := by
      rw [← hy, LinearEquiv.symm_apply_apply]
    have key : Cx.Hmap (P ν).hu i (Hhom (K ν).hf i
        (MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (redZ (ℓ := ℓ) ν))
          (f := redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y)) =
        Cx.Hmap (Lm.ρ_chain ν) i (Cx.Hmap (P (ν + 1)).hu i y) :=
      calc _ = Cx.Hmap (P ν).hu i (Cx.Hmap (isChain_lin (K ν).hf) i
            (MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (redZ (ℓ := ℓ) ν))
              (f := redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y)) :=
            congrArg (Cx.Hmap (P ν).hu i) (Hhom_eq_Hmap (K ν).hf i _)
        _ = Cx.Hmap ((isChain_lin (K ν).hf).comp (P ν).hu) i
            (MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (redZ (ℓ := ℓ) ν))
              (f := redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y) :=
            (Cx.Hmap_comp_apply _ _ i _).symm
        _ = Cx.Hmap ((P (ν + 1)).isChain_ut (Lm.ρ_chain ν)) i
            (MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (redZ (ℓ := ℓ) ν))
              (f := redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i y) :=
            (Cx.Hmap_eq_of_htp _ _ (hKu ν) i _).symm
        _ = Cx.Hmap ((P (ν + 1)).hu.comp (Lm.ρ_chain ν)) i y :=
            Hmap_tildeU (redZ_surjective ν) _ i y
        _ = _ := Cx.Hmap_comp_apply _ _ i y
    apply (Hu ν i).injective
    refine ((Hu ν i).apply_symm_apply _).trans ?_
    refine (Lm.e_red ν i x).trans ?_
    refine (congrArg (Cx.Hmap (Lm.ρ_chain ν) i) hy.symm).trans ?_
    exact key.symm.trans (congrArg (fun z ↦ Hu ν i (Hhom (K ν).hf i
      (MatCx.Hmap (C := (P (ν + 1)).C) (C' := (P (ν + 1)).C.map (redZ (ℓ := ℓ) ν))
        (f := redZ (ℓ := ℓ) ν) (fun _ ↦ rfl) i z))) hy'.symm)
  · obtain ⟨y, hy⟩ := (Hu ν i).surjective (Lm.e ν i x)
    have hy' : (Hu ν i).symm (Lm.e ν i x) = y := by
      rw [← hy, LinearEquiv.symm_apply_apply]
    have key : Cx.Hmap (P ν).hu i (MatCx.Hendo (hφe ν) i y) =
        Cx.Hmap (Lm.F_chain ν) i (Cx.Hmap (P ν).hu i y) :=
      calc _ = Cx.Hmap (P ν).hu i
            (Cx.Hmap (isChain_lin (C := (P ν).C) (D := (P ν).C) (hφe ν)) i y) :=
            congrArg (Cx.Hmap (P ν).hu i) (Hendo_eq_Hmap (hφe ν) i y)
        _ = Cx.Hmap ((isChain_lin (C := (P ν).C) (D := (P ν).C) (hφe ν)).comp (P ν).hu) i y :=
            (Cx.Hmap_comp_apply _ _ i _).symm
        _ = Cx.Hmap ((P ν).hu.comp (Lm.F_chain ν)) i y :=
            (Cx.Hmap_eq_of_htp _ _ (hφu ν) i y).symm
        _ = _ := Cx.Hmap_comp_apply _ _ i y
    apply (Hu ν i).injective
    refine ((Hu ν i).apply_symm_apply _).trans ?_
    refine (Lm.e_frob ν i x).trans ?_
    refine (congrArg (Cx.Hmap (Lm.F_chain ν) i) hy.symm).trans ?_
    exact key.symm.trans (congrArg (fun z ↦ Hu ν i (MatCx.Hendo (hφe ν) i z)) hy'.symm)

end Assembly

end WeilConjectures.TraceFormula.Univ
