-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.purityKunneth_homAlg
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:22.992278+00:00
-- url     : https://prove2.me/submissions/3e3a8e5f-ad5a-48ff-bb54-30c318f59a37

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
import Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section HomologicalHelpers

variable {K : Type u} [CommRing K]

/-- If `C.obj n` is subsingleton, then `C.H n` is subsingleton. -/
private lemma H_subsingleton_of_obj_subsingleton (C : KComplex.{u, v} K) (n : ℤ)
    [Subsingleton (C.obj n)] : Subsingleton (C.H n) := by
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  congr 1
  exact Subtype.ext (Subsingleton.elim x.1 y.1)

/-- Transporting `Subsingleton` cohomology forward across a quasi-isomorphism. -/
private lemma H_subsingleton_of_qis {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hA : Subsingleton (A.H n)) : Subsingleton (B.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).symm.toEquiv hA

/-- Transporting `Subsingleton` cohomology backward across a quasi-isomorphism. -/
private lemma H_subsingleton_of_qis_symm {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hB : Subsingleton (B.H n)) : Subsingleton (A.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).toEquiv hB

/-- If `H^n(Fib (fibCompMap f g)) = 0`, then `H^n(Fib f) = 0` (octahedral vanishing). -/
private lemma fib_vanish_of_fibCompMap_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h : Subsingleton ((KComplex.fib (KComplex.fibCompMap f g)).H n)) :
    Subsingleton ((KComplex.fib f).H n) := by
  let Φ := KComplex.fibCompMap f g
  refine ⟨fun x₁ x₂ => ?_⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have hΦz : Φ.mapH n ((KComplex.fibCompIncl f g).mapH n x) = 0 :=
    (KComplex.fibComp_exact_at_mid f g n _).mpr ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := (KComplex.fib_exact_at_A Φ n _).mp hΦz
  have hw0 : w = 0 := Subsingleton.elim _ _
  have hincl0 : (KComplex.fibCompIncl f g).mapH n x = 0 := by rw [← hw, hw0, map_zero]
  have haux : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (KComplex.fib f).H m),
      (KComplex.fibCompIncl f g).mapH m u = 0 →
      Subsingleton ((KComplex.fib Φ).H m) → u = 0 := by
    intro m hm u hu hsub
    subst hm
    obtain ⟨y, hy⟩ := (KComplex.fibComp_exact_at_left f g (n - 1) u).mp hu
    have hconn0 : KComplex.fibConnecting Φ ((n - 1) + 1)
        ((KComplex.fib g).H_equiv (add_sub_cancel_right (n - 1) 1).symm y) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨z', hz'⟩ := (KComplex.fib_exact_at_B Φ ((n - 1) + 1) _).mp hconn0
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib (g.comp f)).H i),
        Φ.mapH j ((KComplex.fib (g.comp f)).H_equiv hij v) =
          (KComplex.fib g).H_equiv hij (Φ.mapH i v) := by
      intro i j hij v; subst hij; rfl
    have hH_inv : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib g).H i),
        (KComplex.fib g).H_equiv hij.symm ((KComplex.fib g).H_equiv hij v) = v := by
      intro i j hij v; subst hij; rfl
    have hy_im : Φ.mapH (n - 1)
        ((KComplex.fib (g.comp f)).H_equiv (add_sub_cancel_right (n - 1) 1) z') = y := by
      rw [hcomm ((n - 1) + 1 - 1) (n - 1) (add_sub_cancel_right (n - 1) 1) z', hz']
      exact hH_inv (n - 1) ((n - 1) + 1 - 1) (add_sub_cancel_right (n - 1) 1).symm y
    rw [← hy]
    exact (KComplex.fibComp_exact_at_right f g (n - 1) y).mpr ⟨_, hy_im⟩
  exact haux n (sub_add_cancel n 1) x hincl0 h

/-- Naturality of `tensorFibMap` in the right tensor factor `C₁ → C₂`. -/
private lemma tensorFibMap_natural_right {A B C₁ C₂ : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap C₁ C₂) (hB : B.IsNatSupported)
    (hsq : (tensorChainMap f (KChainMap.id C₂)).comp (tensorChainMap (KChainMap.id A) g) =
      (tensorChainMap (KChainMap.id B) g).comp (tensorChainMap f (KChainMap.id C₁))) :
    (KComplex.fibMap (tensorChainMap (KChainMap.id A) g)
        (tensorChainMap (KChainMap.id B) g) hsq).comp (tensorFibMap (C := C₁) f hB) =
      (tensorFibMap (C := C₂) f hB).comp
        (tensorChainMap (KChainMap.id (KComplex.fib f)) g) := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc k =>
    have hsub : Subsingleton
        ((KComplex.fib (tensorChainMap f (KChainMap.id C₂))).obj (Int.negSucc k)) :=
      KComplex.fib_isNatSupported _ (tensorComplex_isNatSupported A C₂)
        (tensorComplex_isNatSupported B C₂) k
    exact LinearMap.ext fun _ => @Subsingleton.elim _ hsub _ _
  | ofNat m =>
    refine LinearMap.ext fun (x : (tensorBicomplex (KComplex.fib f) C₁).totObj m) =>
      Prod.ext ?_ ?_
    · funext p q h
      have hmap : TensorProduct.map
            (LinearMap.id : A.obj (Int.ofNat p) →ₗ[K] A.obj (Int.ofNat p)) (g.f (Int.ofNat q)) ∘ₗ
          TensorProduct.map (LinearMap.fst K (A.obj (Int.ofNat p)) (B.obj (Int.ofNat p - 1)))
            LinearMap.id =
        TensorProduct.map (LinearMap.fst K (A.obj (Int.ofNat p)) (B.obj (Int.ofNat p - 1)))
            LinearMap.id ∘ₗ
          TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) :=
        TensorProduct.ext' fun _ _ => rfl
      exact LinearMap.congr_fun hmap (x p q h)
    · cases m with
      | zero =>
        have hsub : Subsingleton ((tensorComplex B C₂).obj (Int.ofNat 0 - 1)) := by
          have : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
          rw [this]; exact inferInstanceAs (Subsingleton PUnit)
        exact @Subsingleton.elim _ hsub _ _
      | succ m' =>
        have e : Int.ofNat m' = Int.ofNat (m' + 1) - 1 := by
          change (m' : ℤ) = (m' + 1 : ℤ) - 1; omega
        let projB : ∀ p' : ℕ, (KComplex.fib f).obj (Int.ofNat (p' + 1)) →ₗ[K]
            B.obj (Int.ofNat p') :=
          fun p' => (B.objEq (show Int.ofNat (p' + 1) - 1 = Int.ofNat p' by
            change (p' + 1 : ℤ) - 1 = p'; omega)).toLinearMap.comp (LinearMap.snd K _ _)
        let gx₁ : (tensorBicomplex B C₁).totObj m' := fun p' q h =>
          TensorProduct.map (projB p') LinearMap.id (x (p' + 1) q ⟨by have := h.down; omega⟩)
        let y : (tensorBicomplex (KComplex.fib f) C₂).totObj (m' + 1) := fun p q h =>
          TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) (x p q h)
        let gx₂ : (tensorBicomplex B C₂).totObj m' := fun p' q h =>
          TensorProduct.map (projB p') LinearMap.id (y (p' + 1) q ⟨by have := h.down; omega⟩)
        change (tensorChainMap (KChainMap.id B) g).f (Int.ofNat (m' + 1) - 1)
            ((tensorComplex B C₁).objEq e gx₁) = (tensorComplex B C₂).objEq e gx₂
        refine (KChainMap.f_objEq (tensorChainMap (KChainMap.id B) g) e gx₁).trans
          (congrArg ((tensorComplex B C₂).objEq e) ?_)
        funext p' q h
        have hmap2 : TensorProduct.map
              (LinearMap.id : B.obj (Int.ofNat p') →ₗ[K] B.obj (Int.ofNat p'))
              (g.f (Int.ofNat q)) ∘ₗ
            TensorProduct.map (projB p') LinearMap.id =
          TensorProduct.map (projB p') LinearMap.id ∘ₗ
            TensorProduct.map LinearMap.id (g.f (Int.ofNat q)) :=
          TensorProduct.ext' fun _ _ => rfl
        exact LinearMap.congr_fun hmap2 (x (p' + 1) q ⟨by have := h.down; omega⟩)

private lemma tensorProduct_subsingleton_left {M N : Type v} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hM : Subsingleton M) : Subsingleton (M ⊗[K] N) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : M ⊗[K] N, z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      have hm : m = 0 := @Subsingleton.elim _ hM m 0
      rw [hm, TensorProduct.zero_tmul]
    | add z₁ z₂ h1 h2 => rw [h1, h2, add_zero]
  rw [hzero x, hzero y]

private lemma tensorProduct_subsingleton_right {M N : Type v} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (hN : Subsingleton N) : Subsingleton (M ⊗[K] N) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : M ⊗[K] N, z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      have hn : n = 0 := @Subsingleton.elim _ hN n 0
      rw [hn, TensorProduct.tmul_zero]
    | add z₁ z₂ h1 h2 => rw [h1, h2, add_zero]
  rw [hzero x, hzero y]

end HomologicalHelpers

section FieldHomologicalHelpers

variable {K : Type u} [Field K]

/-- Over a field `K`, if `H^p(A) = 0` for `p < a` and `H^q(B) = 0` for `q < b`, then
`H^n(A ⊗_K B) = 0` for all `n < a + b`. -/
private lemma tensorComplex_H_subsingleton_of_vanish (A B : KComplex.{u, v} K)
    (hA : A.IsNatSupported) (hB : B.IsNatSupported) (a b : ℤ)
    (ha : ∀ p : ℤ, p < a → Subsingleton (A.H p))
    (hb : ∀ q : ℤ, q < b → Subsingleton (B.H q))
    (n : ℤ) (hn : n < a + b) : Subsingleton ((tensorComplex A B).H n) := by
  cases n with
  | negSucc k =>
    have hsub : Subsingleton ((tensorComplex A B).obj (Int.negSucc k)) :=
      tensorComplex_isNatSupported A B k
    exact @H_subsingleton_of_obj_subsingleton _ _ (tensorComplex A B) (Int.negSucc k) hsub
  | ofNat m =>
    have htot : Subsingleton ((tensorBicomplex (cohomComplex A) (cohomComplex B)).totObj m) := by
      refine ⟨fun x y => ?_⟩
      funext p q hpq
      have hsub : Subsingleton (A.H (Int.ofNat p) ⊗[K] B.H (Int.ofNat q)) := by
        have hlt : (p : ℤ) + (q : ℤ) < a + b := by
          have : p + q = m := hpq.down
          have hm : (m : ℤ) < a + b := hn
          omega
        by_cases hp : (p : ℤ) < a
        · exact tensorProduct_subsingleton_left (ha (Int.ofNat p) hp)
        · have hq : (q : ℤ) < b := by omega
          exact tensorProduct_subsingleton_right (hb (Int.ofNat q) hq)
      exact @Subsingleton.elim _ hsub _ _
    exact @Equiv.subsingleton _ _ (kunnethAlgEquiv A B hA hB m).symm.toEquiv htot

/-- Pure algebraic Künneth vanishing for the iterated fiber `Fib(Fib(rA ⊗ id) → Fib(rA ⊗ id))`. -/
lemma fib_fibMap_tensor_vanish {A₁ A₂ B₁ B₂ : KComplex.{u, v} K}
    (rA : KChainMap A₁ A₂) (rB : KChainMap B₁ B₂)
    (hA₁ : A₁.IsNatSupported) (hA₂ : A₂.IsNatSupported)
    (hB₁ : B₁.IsNatSupported) (hB₂ : B₂.IsNatSupported)
    (hsq : (tensorChainMap rA (KChainMap.id B₂)).comp (tensorChainMap (KChainMap.id A₁) rB) =
      (tensorChainMap (KChainMap.id A₂) rB).comp (tensorChainMap rA (KChainMap.id B₁)))
    (a b : ℤ)
    (ha : ∀ p : ℤ, p < a → Subsingleton ((KComplex.fib rA).H p))
    (hb : ∀ q : ℤ, q < b → Subsingleton ((KComplex.fib rB).H q))
    (n : ℤ) (hn : n < a + b) :
    Subsingleton ((KComplex.fib (KComplex.fibMap (tensorChainMap (KChainMap.id A₁) rB)
      (tensorChainMap (KChainMap.id A₂) rB) hsq)).H n) := by
  let FA := KComplex.fib rA
  let FB := KComplex.fib rB
  have hFA : FA.IsNatSupported := KComplex.fib_isNatSupported rA hA₁ hA₂
  have hFB : FB.IsNatSupported := KComplex.fib_isNatSupported rB hB₁ hB₂
  have h0 : Subsingleton ((tensorComplex FA FB).H n) :=
    tensorComplex_H_subsingleton_of_vanish FA FB hFA hFB a b ha hb n hn
  -- Step 1: `FA ⊗ FB ≃_qis FB ⊗ FA`
  have h1 : Subsingleton ((tensorComplex FB FA).H n) :=
    H_subsingleton_of_qis (tensorSwap FA FB) (tensorSwap_isQuasiIso FA FB) n h0
  -- Step 2: `FB ⊗ FA ≃_qis Fib(rB ⊗ id_FA)`
  have h2 : Subsingleton ((KComplex.fib (tensorChainMap rB (KChainMap.id FA))).H n) :=
    H_subsingleton_of_qis (tensorFibMap (C := FA) rB hB₂)
      (tensorFibMap_isQuasiIso (C := FA) rB hB₂) n h1
  -- Step 3: `Fib(rB ⊗ id_FA) ≃_qis Fib(id_FA ⊗ rB)` via `tensorSwap`
  have hsw : (tensorChainMap (KChainMap.id FA) rB).comp (tensorSwap B₁ FA) =
      (tensorSwap B₂ FA).comp (tensorChainMap rB (KChainMap.id FA)) :=
    (tensorSwap_natural rB (KChainMap.id FA)).symm
  have h3 : Subsingleton ((KComplex.fib (tensorChainMap (KChainMap.id FA) rB)).H n) :=
    H_subsingleton_of_qis
      (KComplex.fibMap (tensorSwap B₁ FA) (tensorSwap B₂ FA) hsw)
      (KComplex.fibMap_isQuasiIso _ _ hsw (tensorSwap_isQuasiIso B₁ FA)
        (tensorSwap_isQuasiIso B₂ FA)) n h2
  -- Step 4: `Fib(id_FA ⊗ rB) ≃_qis Fib(fibMap (id_A₁ ⊗ rB) (id_A₂ ⊗ rB))` via `tensorFibMap`
  have hnat := tensorFibMap_natural_right rA rB hA₂ hsq
  exact H_subsingleton_of_qis
    (KComplex.fibMap (tensorFibMap (C := B₁) rA hA₂) (tensorFibMap (C := B₂) rA hA₂) hnat)
    (KComplex.fibMap_isQuasiIso _ _ hnat
      (tensorFibMap_isQuasiIso (C := B₁) rA hA₂) (tensorFibMap_isQuasiIso (C := B₂) rA hA₂))
    n h3

end FieldHomologicalHelpers

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.PurityKunnethHomAlgProp.{u, v} :=
  @HodgeComputer.CechDeRham.fib_fibMap_tensor_vanish.{u, v}
