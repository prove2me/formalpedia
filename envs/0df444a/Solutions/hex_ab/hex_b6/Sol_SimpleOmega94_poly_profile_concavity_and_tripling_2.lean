-- Prove2me | solution 2 for SimpleOmega94.poly_profile_concavity_and_tripling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:03:43.52434+00:00
-- url     : https://prove2.me/submissions/d7a9ec28-3db2-43a1-a43f-273ea8fa8cf1

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul
import Theorems.hex_75.hex_5e.Thm_SimpleOmega94_spectrum_poly_degeneration
import Theorems.hex_e0.hex_be.Thm_SimpleOmega94_shared_leg_sum_bound
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

universe u

open MME SimpleOmega94 PiTensorProduct TensorProduct BigOperators Filter Topology

namespace SimpleOmega94.PolyProfile

/-! ## Step 1: Elementary structural properties of `polyMulObj` -/

private def evalCoord {K : Type u} [Field K] {n : ℕ} (k : Fin n) : (Fin n → K) →ₗ[K] K where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma interchange_tprod_eq {K : Type u} [Field K] {V W : Fin 3 → Type u}
    [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]
    [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)]
    (u : ∀ s, V s) (v : ∀ s, W s) :
    MME.interchange (tprod K u) (tprod K v) = tprod K (fun s => u s ⊗ₜ[K] v s) := by
  show (MME.interchange (tprod K u)) (tprod K v) = _
  unfold MME.interchange; rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner u)) (tprod K v) = _
  rw [PiTensorProduct.lift.tprod]; rfl

private lemma kron_t_eq_sum_double {K : Type u} [Field K] (X Y : TensorObj K 3)
    {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (u : α → ∀ s, X.V s) (v : β → γ → ∀ s, Y.V s)
    (hX : X.t = ∑ a ∈ s₁, tprod K (s := X.V) (u a))
    (hY : Y.t = ∑ b ∈ s₂, ∑ c ∈ s₃, tprod K (s := Y.V) (v b c)) :
    (TensorObj.kron X Y).t =
      ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃,
        tprod K (s := (TensorObj.kron X Y).V) (fun s => u a s ⊗ₜ[K] v b c s) := by
  show MME.interchange (V := X.V) (W := Y.V) X.t Y.t = _
  have ha : MME.interchange (V := X.V) (W := Y.V) X.t =
      ∑ a ∈ s₁, MME.interchange (V := X.V) (W := Y.V) (tprod K (s := X.V) (u a)) := by
    rw [hX, map_sum]
  rw [ha, LinearMap.sum_apply, hY]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => interchange_tprod_eq (u a) (v b c)

private lemma kron_t_eq_double_sum {K : Type u} [Field K] (X Y : TensorObj K 3)
    {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (u : α → β → ∀ s, X.V s) (v : γ → ∀ s, Y.V s)
    (hX : X.t = ∑ a ∈ s₁, ∑ b ∈ s₂, tprod K (s := X.V) (u a b))
    (hY : Y.t = ∑ c ∈ s₃, tprod K (s := Y.V) (v c)) :
    (TensorObj.kron X Y).t =
      ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃,
        tprod K (s := (TensorObj.kron X Y).V) (fun s => u a b s ⊗ₜ[K] v c s) := by
  show MME.interchange (V := X.V) (W := Y.V) X.t Y.t = _
  have ha : MME.interchange (V := X.V) (W := Y.V) X.t =
      ∑ a ∈ s₁, ∑ b ∈ s₂, MME.interchange (V := X.V) (W := Y.V) (tprod K (s := X.V) (u a b)) := by
    rw [hX, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_sum ..
  rw [ha, LinearMap.sum_apply, hY]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => interchange_tprod_eq (u a b) (v c)

private lemma map_tprod_mkVec {K : Type u} [Field K]
    {V0 V1 V2 W0 W1 W2 : Type u}
    [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1] [AddCommGroup V2] [Module K V2]
    [AddCommGroup W0] [Module K W0] [AddCommGroup W1] [Module K W1] [AddCommGroup W2] [Module K W2]
    (F : ∀ s : Fin 3, mkSpaces V0 V1 V2 s →ₗ[K] mkSpaces W0 W1 W2 s)
    (v0 : V0) (v1 : V1) (v2 : V2) :
    PiTensorProduct.map F (tprod K (mkVec v0 v1 v2)) =
    tprod K (mkVec (F 0 v0) (F 1 v1) (F 2 v2)) := by
  rw [PiTensorProduct.map_tprod]
  congr 1; funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private lemma map_tprod_kron3 {K : Type u} [Field K]
    {V0 V1 V2 W0 W1 W2 U0 U1 U2 : Type u}
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1] [Module K V1] [Module.Finite K V1]
    [AddCommGroup V2] [Module K V2] [Module.Finite K V2]
    [AddCommGroup W0] [Module K W0] [Module.Finite K W0]
    [AddCommGroup W1] [Module K W1] [Module.Finite K W1]
    [AddCommGroup W2] [Module K W2] [Module.Finite K W2]
    [AddCommGroup U0] [Module K U0] [AddCommGroup U1] [Module K U1] [AddCommGroup U2] [Module K U2]
    (tA : PiTensorProduct K (mkSpaces V0 V1 V2)) (tB : PiTensorProduct K (mkSpaces W0 W1 W2))
    (f0 : (V0 ⊗[K] W0) →ₗ[K] U0) (f1 : (V1 ⊗[K] W1) →ₗ[K] U1) (f2 : (V2 ⊗[K] W2) →ₗ[K] U2)
    (v0 : V0) (v1 : V1) (v2 : V2) (w0 : W0) (w1 : W1) (w2 : W2) :
    PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2 :
      (TensorObj.kron (mkObj K V0 V1 V2 tA) (mkObj K W0 W1 W2 tB)).V s →ₗ[K] mkSpaces U0 U1 U2 s))
      (tprod K (s := (TensorObj.kron (mkObj K V0 V1 V2 tA) (mkObj K W0 W1 W2 tB)).V)
        (fun s => (mkVec v0 v1 v2 s ⊗ₜ[K] mkVec w0 w1 w2 s :
          (TensorObj.kron (mkObj K V0 V1 V2 tA) (mkObj K W0 W1 W2 tB)).V s))) =
    tprod K (mkVec (f0 (v0 ⊗ₜ[K] w0)) (f1 (v1 ⊗ₜ[K] w1)) (f2 (v2 ⊗ₜ[K] w2))) :=
  (PiTensorProduct.map_tprod _ _).trans (by
    congr 1; funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)

private lemma tprod_mkVec_neg2 {K : Type u} [Field K] {V0 V1 V2 : Type u}
    [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1] [AddCommGroup V2] [Module K V2]
    (v0 : V0) (v1 : V1) (v2 : V2) :
    tprod K (mkVec v0 v1 (-v2)) = -(tprod K (mkVec v0 v1 v2)) := by
  have h1 : mkVec v0 v1 (-v2) = Function.update (mkVec v0 v1 v2) 2 (-(mkVec v0 v1 v2 2)) := by
    funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [h1, MultilinearMap.map_update_neg, Function.update_eq_self]

private lemma tprod_mkVec_neg1_neg2 {K : Type u} [Field K] {V0 V1 V2 : Type u}
    [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1] [AddCommGroup V2] [Module K V2]
    (v0 : V0) (v1 : V1) (v2 : V2) :
    tprod K (mkVec v0 (-v1) (-v2)) = tprod K (mkVec v0 v1 v2) := by
  rw [tprod_mkVec_neg2]
  have h1 : mkVec v0 (-v1) v2 = Function.update (mkVec v0 v1 v2) 1 (-(mkVec v0 v1 v2 1)) := by
    funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  rw [h1, MultilinearMap.map_update_neg, Function.update_eq_self, neg_neg]

private lemma phi_nonneg {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (x : TensorQ K 3) :
    0 ≤ φ x := by
  rw [← map_zero φ]
  exact φ.monotone' ((tensorPreorder K).zero_le x)

private lemma sum_dite_zero {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : ∀ a, p a → M) :
    (∑ a ∈ s, if h : p a then f a h else 0) =
      ∑ a ∈ s.filter p, if h : p a then f a h else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  have h0 : (∑ a ∈ s.filter (fun a => ¬ p a), if h : p a then f a h else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => dif_neg (Finset.mem_filter.mp ha).2
  rw [h0, add_zero]

/-- Monotonicity of `polyMulObj K a b` in both dimensions. -/
private lemma polyMulObj_mono {K : Type u} [Field K] {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    TensorObj.Restrict (polyMulObj K a b) (polyMulObj K a' b') := by
  let f0 : (Fin a' → K) →ₗ[K] (Fin a → K) :=
    { toFun := fun v i => v ⟨i.1, lt_of_lt_of_le i.2 ha⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f1 : (Fin b' → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun v j => v ⟨j.1, lt_of_lt_of_le j.2 hb⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f2 : (Fin (a' + b') → K) →ₗ[K] (Fin (a + b) → K) :=
    { toFun := fun v ℓ => v ⟨ℓ.1, lt_of_lt_of_le ℓ.2 (Nat.add_le_add ha hb)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : ∀ s : Fin 3,
      mkSpaces (Fin a' → K) (Fin b' → K) (Fin (a' + b') → K) s →ₗ[K]
      mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K) s := fun s =>
    match s with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (∑ i : Fin a', ∑ j : Fin b',
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a' + b')) (1 : K)))) =
      ∑ i : Fin a, ∑ j : Fin b,
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K)))
  rw [map_sum]
  simp_rw [map_sum, PiTensorProduct.map_tprod]
  have hterm : ∀ (i : Fin a') (j : Fin b'),
      tprod K (fun s => f s (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
        (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a' + b')) (1 : K)) s)) =
      if hi : i.1 < a then
        if hj : j.1 < b then
          tprod K (mkVec (Pi.single (⟨i.1, hi⟩ : Fin a) (1 : K))
            (Pi.single (⟨j.1, hj⟩ : Fin b) (1 : K))
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K)))
        else 0
      else 0 := by
    intro i j
    by_cases hi : i.1 < a
    · rw [dif_pos hi]
      by_cases hj : j.1 < b
      · rw [dif_pos hj]
        congr 1; funext s; match s with
        | ⟨0, _⟩ =>
          ext x; simp [f, f0, Pi.single_apply, Fin.ext_iff]
        | ⟨1, _⟩ =>
          ext x; simp [f, f1, Pi.single_apply, Fin.ext_iff]
        | ⟨2, _⟩ =>
          ext x; simp [f, f2, Pi.single_apply, Fin.ext_iff]
      · rw [dif_neg hj]
        have h1 : f 1 (Pi.single j (1 : K)) = 0 := by
          ext x; simp only [f, f1, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Pi.zero_apply]
          have hne : (⟨x.1, lt_of_lt_of_le x.2 hb⟩ : Fin b') ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1
    · rw [dif_neg hi]
      have h0 : f 0 (Pi.single i (1 : K)) = 0 := by
        ext x; simp only [f, f0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Pi.zero_apply]
        have hne : (⟨x.1, lt_of_lt_of_le x.2 ha⟩ : Fin a') ≠ i := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      exact MultilinearMap.map_coord_zero (tprod K) (0 : Fin 3) h0
  simp_rw [hterm]
  have hsum_j : ∀ (i : Fin a') (hi : i.1 < a),
      (∑ j : Fin b', if hj : j.1 < b then
        tprod K (mkVec (Pi.single (⟨i.1, hi⟩ : Fin a) (1 : K) : Fin a → K)
          (Pi.single (⟨j.1, hj⟩ : Fin b) (1 : K) : Fin b → K)
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K) : Fin (a + b) → K)) else 0) =
      ∑ j : Fin b,
        tprod K (mkVec (Pi.single (⟨i.1, hi⟩ : Fin a) (1 : K) : Fin a → K)
          (Pi.single j (1 : K) : Fin b → K)
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K) : Fin (a + b) → K)) := by
    intro i hi
    by_cases hb0 : b = 0
    · subst hb0; simp
    rw [sum_dite_zero]
    refine Finset.sum_nbij (fun j : Fin b' =>
      if hj : j.1 < b then (⟨j.1, hj⟩ : Fin b) else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
      exact Fin.ext hEq
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hb⟩, by simp [j.2], by simp [j.2]⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
  have hsum_i :
      (∑ i : Fin a', ∑ j : Fin b',
        if hi : i.1 < a then
          if hj : j.1 < b then
            tprod K (mkVec (Pi.single (⟨i.1, hi⟩ : Fin a) (1 : K) : Fin a → K)
              (Pi.single (⟨j.1, hj⟩ : Fin b) (1 : K) : Fin b → K)
              (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K) : Fin (a + b) → K))
          else 0
        else 0) =
      ∑ i : Fin a', if hi : i.1 < a then
        ∑ j : Fin b,
          tprod K (mkVec (Pi.single (⟨i.1, hi⟩ : Fin a) (1 : K) : Fin a → K)
            (Pi.single j (1 : K) : Fin b → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K) : Fin (a + b) → K)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < a
    · simp only [dif_pos hi]; exact hsum_j i hi
    · simp only [dif_neg hi, Finset.sum_const_zero]
  by_cases ha0 : a = 0
  · subst ha0; rw [hsum_i]; simp
  rw [hsum_i, sum_dite_zero]
  refine Finset.sum_nbij (fun i : Fin a' =>
    if hi : i.1 < a then (⟨i.1, hi⟩ : Fin a) else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    simp only [dif_pos hi₁, dif_pos hi₂, Fin.mk.injEq] at hEq
    exact Fin.ext hEq
  · intro i _
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 ha⟩, by simp [i.2], by simp [i.2]⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]

/-- For `1 ≤ a` and `1 ≤ b`, `oneObj` restricts to `polyMulObj K a b`, so `1 ≤ φ(polyMulObj K a b)`. -/
private lemma oneObj_restrict_polyMulObj {K : Type u} [Field K] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    TensorObj.Restrict TensorObj.oneObj (polyMulObj K a b) := by
  let f : ∀ s : Fin 3, mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K) s →ₗ[K] K := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj (⟨0, ha⟩ : Fin a)
    | ⟨1, _⟩ => LinearMap.proj (⟨0, hb⟩ : Fin b)
    | ⟨2, _⟩ => LinearMap.proj (⟨0, by omega⟩ : Fin (a + b))
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (∑ i : Fin a, ∑ j : Fin b,
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K)))) =
      tprod K (fun _ : Fin 3 => (1 : K))
  rw [map_sum]
  simp_rw [map_sum, PiTensorProduct.map_tprod]
  rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
  · rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
    · congr 1; funext s; match s with
      | ⟨0, _⟩ => simp [f]
      | ⟨1, _⟩ => simp [f]
      | ⟨2, _⟩ => simp [f]
    · intro j _ hj
      have h1 : f 1 (Pi.single j (1 : K)) = 0 := by simp [f, Ne.symm hj]
      exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : f 0 (Pi.single i (1 : K)) = 0 := by simp [f, Ne.symm hi]
    exact MultilinearMap.map_coord_zero (tprod K) (0 : Fin 3) h0
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Input symmetry: `permObj (Equiv.swap 1 0) (polyMulObj K a b) ≅ polyMulObj K b a`. -/
private lemma permObj_swap10_polyMulObj {K : Type u} [Field K] (a b : ℕ) :
    TensorObj.Isomorphic
      (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (polyMulObj K a b))
      (polyMulObj K b a) := by
  let e2 : (Fin (b + a) → K) ≃ₗ[K] (Fin (a + b) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr (add_comm a b))
  let bwd : ∀ s : Fin 3,
      mkSpaces (Fin b → K) (Fin a → K) (Fin (b + a) → K) s →ₗ[K]
      mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K) ((Equiv.swap (1 : Fin 3) 0).symm s) :=
    fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.id
      | ⟨2, _⟩ => e2.toLinearMap
  let fwd : ∀ s : Fin 3,
      mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K) ((Equiv.swap (1 : Fin 3) 0).symm s) →ₗ[K]
      mkSpaces (Fin b → K) (Fin a → K) (Fin (b + a) → K) s :=
    fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.id
      | ⟨2, _⟩ => e2.symm.toLinearMap
  let tba : PiTensorProduct K (mkSpaces (Fin b → K) (Fin a → K) (Fin (b + a) → K)) :=
    (polyMulObj K b a).t
  have hbwd_t : PiTensorProduct.map bwd tba =
      PiTensorProduct.reindex K (mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K))
        (Equiv.swap (1 : Fin 3) 0) (polyMulObj K a b).t := by
    show PiTensorProduct.map bwd
        (∑ j : Fin b, ∑ i : Fin a,
          tprod K (mkVec (Pi.single j (1 : K)) (Pi.single i (1 : K))
            (Pi.single (⟨j.1 + i.1, by omega⟩ : Fin (b + a)) (1 : K)))) =
      (PiTensorProduct.reindex K (mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K))
        (Equiv.swap (1 : Fin 3) 0))
        (∑ i : Fin a, ∑ j : Fin b,
          tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K))))
    rw [map_sum, map_sum]
    simp_rw [map_sum, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext s; match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ =>
      change e2 (Pi.single (⟨j.1 + i.1, by omega⟩ : Fin (b + a)) (1 : K)) =
        Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K)
      funext x
      change (Pi.single (⟨j.1 + i.1, by omega⟩ : Fin (b + a)) (1 : K) : Fin (b + a) → K)
          (Fin.cast (add_comm a b) x) =
        (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K) : Fin (a + b) → K) x
      simp only [Pi.single_apply, Fin.ext_iff, Fin.val_cast]
      have : x.1 = j.1 + i.1 ↔ x.1 = i.1 + j.1 := by omega
      simp [this]
  have hcomp : (fun s => fwd s ∘ₗ bwd s) = fun _ => LinearMap.id := by
    funext s; match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => exact LinearMap.ext fun x => e2.left_inv x
  refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
  show PiTensorProduct.map fwd
      (PiTensorProduct.reindex K (mkSpaces (Fin a → K) (Fin b → K) (Fin (a + b) → K))
        (Equiv.swap (1 : Fin 3) 0) (polyMulObj K a b).t) = tba
  rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hcomp,
    PiTensorProduct.map_id, LinearMap.id_apply]

/-- `polyMulObj K a b` restricts to `diagObj K 3 (a + b)` over an infinite field `K`. -/
private lemma polyMulObj_restrict_diag {K : Type u} [Field K] [Infinite K] (a b : ℕ) :
    TensorObj.Restrict (polyMulObj K a b) (TensorObj.diagObj K 3 (a + b)) := by
  set N := a + b
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let α : Fin N → K := fun q => emb q.1
  have hα_inj : Set.InjOn α ↑(Finset.univ : Finset (Fin N)) := fun i _ j _ h =>
    Fin.ext (emb.injective h)
  let w : Fin N → Fin N → K := fun q ℓ => (Lagrange.basis Finset.univ α q).coeff ℓ.1
  have hlag : ∀ (i : Fin a) (j : Fin b) (ℓ : Fin N),
      ∑ q : Fin N, (α q) ^ i.1 * (α q) ^ j.1 * w q ℓ = if ℓ.1 = i.1 + j.1 then 1 else 0 := by
    intro i j ℓ
    let P : Polynomial K := Polynomial.X ^ (i.1 + j.1)
    have hdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
      have hlt : i.1 + j.1 < N := by omega
      exact_mod_cast hlt
    have hinterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P :=
      (Lagrange.eq_interpolate hα_inj hdeg).symm
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ℓ.1) hinterp
    simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      P, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at hcoeff
    have hmul : (∑ q : Fin N, (α q) ^ i.1 * (α q) ^ j.1 * w q ℓ) =
        ∑ q : Fin N, (α q) ^ (i.1 + j.1) * (Lagrange.basis Finset.univ α q).coeff ℓ.1 :=
      Finset.sum_congr rfl fun q _ => by rw [pow_add]
    rw [hmul, hcoeff]
  have hexpand : ∀ (u : Fin a → K) (v : Fin b → K) (z : Fin N → K),
      tprod K (mkVec u v z) =
        ∑ i : Fin a, ∑ j : Fin b, ∑ ℓ : Fin N, (u i * v j * z ℓ) •
          tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) (Pi.single ℓ (1 : K))) := by
    intro u v z
    have hu : u = ∑ i : Fin a, u i • (Pi.single i (1 : K) : Fin a → K) := by
      ext x; simp [Pi.single_apply]
    have hv : v = ∑ j : Fin b, v j • (Pi.single j (1 : K) : Fin b → K) := by
      ext x; simp [Pi.single_apply]
    have hz : z = ∑ ℓ : Fin N, z ℓ • (Pi.single ℓ (1 : K) : Fin N → K) := by
      ext x; simp [Pi.single_apply]
    let f := mkVec u v z
    have s0 : tprod K f = ∑ i : Fin a, u i • tprod K (Function.update f 0 (Pi.single i (1 : K))) := by
      have hf0 : f = Function.update f 0 (∑ i : Fin a, u i • (Pi.single i (1 : K) : Fin a → K)) := by
        funext s; fin_cases s
        · simpa [f, mkVec] using hu
        · simp [f, mkVec]
        · simp [f, mkVec]
      conv_lhs => rw [hf0]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun i _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s0]
    refine Finset.sum_congr rfl fun i _ => ?_
    let f₁ := Function.update f 0 (Pi.single i (1 : K))
    have s1 : tprod K f₁ = ∑ j : Fin b, v j • tprod K (Function.update f₁ 1 (Pi.single j (1 : K))) := by
      have hf1 : f₁ = Function.update f₁ 1 (∑ j : Fin b, v j • (Pi.single j (1 : K) : Fin b → K)) := by
        funext s; fin_cases s
        · simp [f₁]
        · simpa [f₁, f, mkVec] using hv
        · simp [f₁]
      conv_lhs => rw [hf1]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun j _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let f₂ := Function.update f₁ 1 (Pi.single j (1 : K))
    have s2 : tprod K f₂ = ∑ ℓ : Fin N, z ℓ • tprod K (Function.update f₂ 2 (Pi.single ℓ (1 : K))) := by
      have hf2 : f₂ = Function.update f₂ 2 (∑ ℓ : Fin N, z ℓ • (Pi.single ℓ (1 : K) : Fin N → K)) := by
        funext s; fin_cases s
        · simp [f₂]
        · simp [f₂]
        · simpa [f₂, f₁, f, mkVec] using hz
      conv_lhs => rw [hf2]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun ℓ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s2, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [smul_smul, smul_smul]
    congr 2; funext s; fin_cases s <;> simp [f₂, f₁, mkVec]
  let f0 : (Fin N → K) →ₗ[K] (Fin a → K) :=
    { toFun := fun v i => ∑ q : Fin N, v q * (α q) ^ i.1
      map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [mul_assoc, Finset.mul_sum] }
  let f1 : (Fin N → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun v j => ∑ q : Fin N, v q * (α q) ^ j.1
      map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [mul_assoc, Finset.mul_sum] }
  let f2 : (Fin N → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun v ℓ => ∑ q : Fin N, v q * w q ℓ
      map_add' := fun x y => by ext ℓ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext ℓ; simp [mul_assoc, Finset.mul_sum] }
  let f : ∀ s : Fin 3, (Fin N → K) →ₗ[K] mkSpaces (Fin a → K) (Fin b → K) (Fin N → K) s := fun s =>
    match s with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (∑ q : Fin N, tprod K (fun _ : Fin 3 => (Pi.single q (1 : K) : Fin N → K))) =
      ∑ i : Fin a, ∑ j : Fin b,
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin N) (1 : K)))
  rw [map_sum]
  have hq : ∀ q : Fin N,
      PiTensorProduct.map f (tprod K (fun _ : Fin 3 => (Pi.single q (1 : K) : Fin N → K))) =
        tprod K (mkVec (fun i : Fin a => (α q) ^ i.1) (fun j : Fin b => (α q) ^ j.1) (w q)) := by
    intro q
    rw [PiTensorProduct.map_tprod]
    congr 1; funext s; match s with
    | ⟨0, _⟩ => ext i; simp [f, f0, Pi.single_apply]
    | ⟨1, _⟩ => ext j; simp [f, f1, Pi.single_apply]
    | ⟨2, _⟩ => ext ℓ; simp [f, f2, Pi.single_apply]
  rw [Finset.sum_congr rfl fun q _ => (hq q).trans (hexpand _ _ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner :
      (∑ ℓ : Fin N, ∑ q : Fin N, ((α q) ^ i.1 * (α q) ^ j.1 * w q ℓ) •
        tprod K (mkVec (Pi.single i (1 : K) : Fin a → K) (Pi.single j (1 : K) : Fin b → K) (Pi.single ℓ (1 : K) : Fin N → K))) =
      ∑ ℓ : Fin N, (if ℓ.1 = i.1 + j.1 then (1 : K) else 0) •
        tprod K (mkVec (Pi.single i (1 : K) : Fin a → K) (Pi.single j (1 : K) : Fin b → K) (Pi.single ℓ (1 : K) : Fin N → K)) := by
    refine Finset.sum_congr rfl fun ℓ _ => by rw [← Finset.sum_smul, hlag i j ℓ]
  rw [hinner]
  let ℓ₀ : Fin N := ⟨i.1 + j.1, by omega⟩
  rw [Finset.sum_eq_single ℓ₀]
  · simp [ℓ₀]
  · intro ℓ _ hℓ
    have hne : ℓ.1 ≠ i.1 + j.1 := fun h => hℓ (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma phi_polyMulObj_le_add {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (a b : ℕ) :
    φ (TensorQ.toQ (polyMulObj K a b)) ≤ (a + b : ℕ) := by
  have h := φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_restrict_diag (K := K) a b))
  have hdiag : TensorQ.toQ (TensorObj.diagObj K 3 (a + b)) = ((a + b : ℕ) : TensorQ K 3) := rfl
  rwa [hdiag, map_natCast] at h

/-! ## Step 2: Supermultiplicativity `q * φ(M(a, b)) ≤ φ(M(q*a, q*b))` -/

private lemma max_zero_add_ge (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    max 0 (x + y) ≤ max 0 x + max 0 y ∧
      (max 0 x + max 0 y = max 0 (x + y) ↔ (0 < x ↔ 0 < y)) := by
  constructor <;> omega

private lemma phi_polyMulObj_supermul {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    {q a b : ℕ} (_hq : 1 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (q : ℝ) * φ (TensorQ.toQ (polyMulObj K a b)) ≤
      φ (TensorQ.toQ (polyMulObj K (q * a) (q * b))) := by
  -- Piecewise-linear weights on `Fin (q*a)`, `Fin (q*b)`, `Fin (q*a + q*b)`.
  let posNat (z : ℤ) : ℕ := (max 0 z).toNat
  let w0 (i : Fin (q * a)) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ)))
  let w1 (j : Fin (q * b)) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ)))
  let w2 (ℓ : Fin (q * a + q * b)) : ℕ :=
    ∑ p ∈ Finset.Ico 1 q, posNat (2 * (ℓ.1 : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ)))
  have hterm_ge : ∀ (i : Fin (q * a)) (j : Fin (q * b)),
      w2 ⟨i.1 + j.1, by omega⟩ ≤ w0 i + w1 j := by
    intro i j
    simp only [w0, w1, w2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [posNat]
    have hx : 2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ)) ≠ 0 := by omega
    have hy : 2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ)) ≠ 0 := by omega
    have hsum : (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
        (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
        2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ)) := by
      push_cast; ring
    have h := (max_zero_add_ge _ _ hx hy).1
    rw [hsum] at h
    omega
  have hterm_eq_iff : ∀ (i : Fin (q * a)) (j : Fin (q * b)),
      w0 i + w1 j - w2 ⟨i.1 + j.1, by omega⟩ = 0 ↔ i.1 / a = j.1 / b := by
    intro i j
    have hle := hterm_ge i j
    have heq0 : w0 i + w1 j - w2 ⟨i.1 + j.1, by omega⟩ = 0 ↔
        w0 i + w1 j = w2 ⟨i.1 + j.1, by omega⟩ := by omega
    rw [heq0]
    simp only [w0, w1, w2, ← Finset.sum_add_distrib]
    have hsum_eq :
        (∑ p ∈ Finset.Ico 1 q, (posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
          posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))))) =
        ∑ p ∈ Finset.Ico 1 q, posNat (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ))) ↔
        ∀ p ∈ Finset.Ico 1 q,
          posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
          posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
          posNat (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ))) := by
      constructor
      · intro h p hp
        have hle_all : ∀ p' ∈ Finset.Ico 1 q,
            posNat (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p' : ℤ) * ((a + b : ℕ) : ℤ))) ≤
            posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (a : ℤ))) +
            posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (b : ℤ))) := by
          intro p' _
          simp only [posNat]
          have hsum' : (2 * (i.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (a : ℤ))) +
              (2 * (j.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (b : ℤ))) =
              2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p' : ℤ) * ((a + b : ℕ) : ℤ)) := by
            push_cast; ring
          have := (max_zero_add_ge (2 * (i.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (a : ℤ)))
            (2 * (j.1 : ℤ) + 1 - 2 * ((p' : ℤ) * (b : ℤ))) (by omega) (by omega)).1
          rw [hsum'] at this; omega
        exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp h.symm p hp).symm
      · intro h; exact Finset.sum_congr rfl h
    rw [hsum_eq]
    have hsign : ∀ p ∈ Finset.Ico 1 q,
        (posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
         posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
         posNat (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ)))) ↔
        (p ≤ i.1 / a ↔ p ≤ j.1 / b) := by
      intro p _
      have hsum' : (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
          (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
          2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ)) := by
        push_cast; ring
      have hiff := (max_zero_add_ge (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ)))
        (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) (by omega) (by omega)).2
      rw [hsum'] at hiff
      have hpos_i : 0 < 2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ)) ↔ p ≤ i.1 / a := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < a)]
        constructor <;> intro h
        · have : (p : ℤ) * (a : ℤ) ≤ (i.1 : ℤ) := by omega
          exact_mod_cast this
        · have : (p : ℤ) * (a : ℤ) ≤ (i.1 : ℤ) := by exact_mod_cast h
          omega
      have hpos_j : 0 < 2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ)) ↔ p ≤ j.1 / b := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < b)]
        constructor <;> intro h
        · have : (p : ℤ) * (b : ℤ) ≤ (j.1 : ℤ) := by omega
          exact_mod_cast this
        · have : (p : ℤ) * (b : ℤ) ≤ (j.1 : ℤ) := by exact_mod_cast h
          omega
      have hnat_int :
          posNat (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
          posNat (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
          posNat (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ))) ↔
          max 0 (2 * (i.1 : ℤ) + 1 - 2 * ((p : ℤ) * (a : ℤ))) +
          max 0 (2 * (j.1 : ℤ) + 1 - 2 * ((p : ℤ) * (b : ℤ))) =
          max 0 (2 * ((i.1 + j.1 : ℕ) : ℤ) + 2 - 2 * ((p : ℤ) * ((a + b : ℕ) : ℤ))) := by
        simp only [posNat]; omega
      rw [hnat_int, hiff, hpos_i, hpos_j]
    have hbound_i : i.1 / a < q := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm q a))
    have hbound_j : j.1 / b < q := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm q b))
    constructor
    · intro hall
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : j.1 / b ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt), hbound_j⟩
        have h := (hsign (j.1 / b) hp).mp (hall (j.1 / b) hp)
        have : j.1 / b ≤ i.1 / a := h.mpr (le_refl _)
        omega
      · have hp : i.1 / a ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hgt), hbound_i⟩
        have h := (hsign (i.1 / a) hp).mp (hall (i.1 / a) hp)
        have : i.1 / a ≤ j.1 / b := h.mp (le_refl _)
        omega
    · intro heq p hp
      exact (hsign p hp).mpr (by rw [heq])
  -- Degree bound `D` for `w0 i + w1 j - w2 (i + j)`.
  let V : Fin 3 → Type u := mkSpaces (Fin (q * a) → K) (Fin (q * b) → K) (Fin (q * a + q * b) → K)
  let exp (i : Fin (q * a)) (j : Fin (q * b)) : ℕ := w0 i + w1 j - w2 ⟨i.1 + j.1, by omega⟩
  let D : ℕ := ∑ i : Fin (q * a), w0 i + ∑ j : Fin (q * b), w1 j
  have hexp_lt : ∀ i j, exp i j < D + 1 := by
    intro i j
    have h1 : w0 i ≤ ∑ i' : Fin (q * a), w0 i' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : w1 j ≤ ∑ j' : Fin (q * b), w1 j' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    dsimp only [exp, D]; omega
  let term (i : Fin (q * a)) (j : Fin (q * b)) : PiTensorProduct K V :=
    tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
      (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (q * a + q * b)) (1 : K)))
  let C : Fin (D + 1) → PiTensorProduct K V := fun k =>
    ∑ i : Fin (q * a), ∑ j : Fin (q * b), if exp i j = k.1 then term i j else 0
  have hdegen : ∀ ε : K, ε ≠ 0 →
      φ (TensorQ.toQ ⟨V, ∑ k : Fin (D + 1), ε ^ (k : ℕ) • C k⟩) ≤
        φ (TensorQ.toQ (polyMulObj K (q * a) (q * b))) := by
    intro ε hε
    let f0 : (Fin (q * a) → K) →ₗ[K] (Fin (q * a) → K) :=
      { toFun := fun v i => ε ^ (w0 i) * v i
        map_add' := fun _ _ => by ext i; simp [mul_add]
        map_smul' := fun _ _ => by ext i; simp; ring }
    let f1 : (Fin (q * b) → K) →ₗ[K] (Fin (q * b) → K) :=
      { toFun := fun v j => ε ^ (w1 j) * v j
        map_add' := fun _ _ => by ext j; simp [mul_add]
        map_smul' := fun _ _ => by ext j; simp; ring }
    let f2 : (Fin (q * a + q * b) → K) →ₗ[K] (Fin (q * a + q * b) → K) :=
      { toFun := fun v ℓ => (ε⁻¹) ^ (w2 ℓ) * v ℓ
        map_add' := fun _ _ => by ext ℓ; simp [mul_add]
        map_smul' := fun _ _ => by ext ℓ; simp; ring }
    let f : ∀ s : Fin 3, V s →ₗ[K] V s := fun s =>
      match s with | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2
    refine φ.monotone' ((tensorPreorder_le_toQ _ _).mpr ⟨f, ?_⟩)
    show PiTensorProduct.map f (∑ i : Fin (q * a), ∑ j : Fin (q * b), term i j) =
      ∑ k : Fin (D + 1), ε ^ (k : ℕ) • C k
    rw [map_sum]
    simp_rw [map_sum]
    have hmap_term : ∀ i j, PiTensorProduct.map f (term i j) = ε ^ (exp i j) • term i j := by
      intro i j
      dsimp only [term]
      rw [PiTensorProduct.map_tprod]
      let g : ∀ s : Fin 3, V s := mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
        (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (q * a + q * b)) (1 : K))
      have h0 : f 0 (g 0) = ε ^ (w0 i) • g 0 := by
        ext x
        change ε ^ (w0 x) * (Pi.single i (1 : K) : Fin (q * a) → K) x =
          ε ^ (w0 i) * (Pi.single i (1 : K) : Fin (q * a) → K) x
        by_cases h : x = i <;> simp [h]
      have h1 : f 1 (g 1) = ε ^ (w1 j) • g 1 := by
        ext x
        change ε ^ (w1 x) * (Pi.single j (1 : K) : Fin (q * b) → K) x =
          ε ^ (w1 j) * (Pi.single j (1 : K) : Fin (q * b) → K) x
        by_cases h : x = j <;> simp [h]
      have h2 : f 2 (g 2) = (ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) • g 2 := by
        ext x
        change (ε⁻¹) ^ (w2 x) * (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (q * a + q * b)) (1 : K) : Fin (q * a + q * b) → K) x =
          (ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) * (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (q * a + q * b)) (1 : K) : Fin (q * a + q * b) → K) x
        by_cases h : x = ⟨i.1 + j.1, by omega⟩ <;> simp [h]
      have hstep : (fun s => f s (g s)) =
          Function.update (Function.update (Function.update g 0 (ε ^ (w0 i) • g 0))
            1 (ε ^ (w1 j) • g 1)) 2 ((ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) • g 2) := by
        funext s; fin_cases s
        · simpa using h0
        · simpa using h1
        · simpa using h2
      change tprod K (fun s => f s (g s)) = ε ^ (exp i j) • tprod K g
      have hu2 : Function.update (Function.update (Function.update g 0 (ε ^ (w0 i) • g 0))
            1 (ε ^ (w1 j) • g 1)) 2 ((ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) • g 2) =
          Function.update (Function.update (Function.update g 0 (ε ^ (w0 i) • g 0))
            1 (ε ^ (w1 j) • g 1)) 2 ((ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) •
              (Function.update (Function.update g 0 (ε ^ (w0 i) • g 0)) 1 (ε ^ (w1 j) • g 1)) 2) := by simp
      rw [hstep, hu2, MultilinearMap.map_update_smul, Function.update_eq_self]
      have hu1 : Function.update (Function.update g 0 (ε ^ (w0 i) • g 0)) 1 (ε ^ (w1 j) • g 1) =
          Function.update (Function.update g 0 (ε ^ (w0 i) • g 0)) 1
            (ε ^ (w1 j) • (Function.update g 0 (ε ^ (w0 i) • g 0)) 1) := by simp
      rw [hu1, MultilinearMap.map_update_smul, Function.update_eq_self,
        MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul, smul_smul]
      congr 1
      have hadd : w0 i + w1 j = exp i j + w2 ⟨i.1 + j.1, by omega⟩ := by
        have := hterm_ge i j; dsimp only [exp]; omega
      calc (ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) * ε ^ (w1 j) * ε ^ (w0 i)
          = (ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) * ε ^ (w0 i + w1 j) := by rw [pow_add]; ring
        _ = (ε⁻¹) ^ (w2 ⟨i.1 + j.1, by omega⟩) * (ε ^ (exp i j) * ε ^ (w2 ⟨i.1 + j.1, by omega⟩)) := by
            rw [hadd, pow_add]
        _ = ε ^ (exp i j) * ((ε⁻¹ * ε) ^ (w2 ⟨i.1 + j.1, by omega⟩)) := by rw [mul_pow]; ring
        _ = ε ^ (exp i j) := by rw [inv_mul_cancel₀ hε, one_pow, mul_one]
    simp_rw [hmap_term]
    symm
    have hRHS : (∑ k : Fin (D + 1), ε ^ (k : ℕ) • C k) =
        ∑ i : Fin (q * a), ∑ j : Fin (q * b), ∑ k : Fin (D + 1),
          if exp i j = k.1 then ε ^ (k : ℕ) • term i j else 0 := by
      simp only [C, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hRHS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    let k₀ : Fin (D + 1) := ⟨exp i j, hexp_lt i j⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC0_le := SimpleOmega94.spectrum_poly_degeneration φ V D C
    (φ (TensorQ.toQ (polyMulObj K (q * a) (q * b)))) hdegen
  -- Restrict `diagObj K 3 q ⊗ polyMulObj K a b` to `⟨V, C 0⟩` via the block embedding `c * a + r`!
  let target : TensorObj K 3 := TensorObj.kron (TensorObj.diagObj K 3 q) (polyMulObj K a b)
  have htarget_le : TensorObj.Restrict target ⟨V, C 0⟩ := by
    let g0 : (Fin (q * a) → K) →ₗ[K] ((Fin q → K) ⊗[K] (Fin a → K)) :=
      ∑ c : Fin q, ∑ r : Fin a,
        LinearMap.smulRight
          (evalCoord (⟨c.1 * a + r.1, by nlinarith [c.2, r.2]⟩ : Fin (q * a)))
          ((Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single r (1 : K)))
    let g1 : (Fin (q * b) → K) →ₗ[K] ((Fin q → K) ⊗[K] (Fin b → K)) :=
      ∑ c : Fin q, ∑ s : Fin b,
        LinearMap.smulRight
          (evalCoord (⟨c.1 * b + s.1, by nlinarith [c.2, s.2]⟩ : Fin (q * b)))
          ((Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single s (1 : K)))
    let g2 : (Fin (q * a + q * b) → K) →ₗ[K] ((Fin q → K) ⊗[K] (Fin (a + b) → K)) :=
      ∑ c : Fin q, ∑ t : Fin (a + b),
        LinearMap.smulRight
          (evalCoord (⟨c.1 * (a + b) + t.1, by nlinarith [c.2, t.2]⟩ : Fin (q * a + q * b)))
          ((Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single t (1 : K)))
    let g : ∀ s : Fin 3, V s →ₗ[K] target.V s := fun s =>
      match s with | ⟨0, _⟩ => g0 | ⟨1, _⟩ => g1 | ⟨2, _⟩ => g2
    refine ⟨g, ?_⟩
    show PiTensorProduct.map g (C 0) = target.t
    dsimp only [C]
    simp only [map_sum]
    -- Reindex `(i, j)` with `i/a = j/b` to `(c : Fin q, r : Fin a, s : Fin b)`!
    have hblock : ∀ (i : Fin (q * a)) (j : Fin (q * b)),
        PiTensorProduct.map g (if exp i j = (0 : Fin (D + 1)).1 then term i j else 0) =
        if i.1 / a = j.1 / b then
          let c : Fin q := ⟨i.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm q a))⟩
          let r : Fin a := ⟨i.1 % a, Nat.mod_lt _ (by omega)⟩
          let s : Fin b := ⟨j.1 % b, Nat.mod_lt _ (by omega)⟩
          tprod K (s := target.V) (fun m : Fin 3 =>
            ((Pi.single c (1 : K) : (TensorObj.diagObj K 3 q).V m) ⊗ₜ[K]
              (mkVec (Pi.single r (1 : K)) (Pi.single s (1 : K))
                (Pi.single (⟨r.1 + s.1, by omega⟩ : Fin (a + b)) (1 : K)) m : (polyMulObj K a b).V m)))
        else 0 := by
      intro i j
      have h0_iff : exp i j = (0 : Fin (D + 1)).1 ↔ i.1 / a = j.1 / b := by
        simpa only [Fin.val_zero] using hterm_eq_iff i j
      by_cases hdiv : i.1 / a = j.1 / b
      · rw [if_pos (h0_iff.mpr hdiv), if_pos hdiv]
        dsimp only [term]
        rw [PiTensorProduct.map_tprod]
        let c : Fin q := ⟨i.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (mul_comm q a))⟩
        let r : Fin a := ⟨i.1 % a, Nat.mod_lt _ (by omega)⟩
        let s : Fin b := ⟨j.1 % b, Nat.mod_lt _ (by omega)⟩
        have hi_eq : c.1 * a + r.1 = i.1 := by
          have := Nat.div_add_mod i.1 a; simp only [c, r]; linarith
        have hj_eq : c.1 * b + s.1 = j.1 := by
          have := Nat.div_add_mod j.1 b; simp only [c, s]; rw [hdiv]; linarith
        have hij_eq : c.1 * (a + b) + (r.1 + s.1) = i.1 + j.1 := by linarith
        congr 1; funext m; match m with
        | ⟨0, _⟩ =>
          change g0 (Pi.single i (1 : K)) = (Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single r (1 : K))
          simp only [g0, LinearMap.sum_apply, LinearMap.smulRight_apply]
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single r]
            · have : (⟨c.1 * a + r.1, by nlinarith [c.2, r.2]⟩ : Fin (q * a)) = i := Fin.ext hi_eq
              rw [this]; simp [evalCoord]
            · intro r' _ hr'
              have hne : (⟨c.1 * a + r'.1, by nlinarith [c.2, r'.2]⟩ : Fin (q * a)) ≠ i := by
                intro h; apply hr'; apply Fin.ext
                have hv : c.1 * a + r'.1 = c.1 * a + r.1 := (congrArg Fin.val h).trans hi_eq.symm
                exact Nat.add_left_cancel hv
              simp [evalCoord, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c' _ hc'
            refine Finset.sum_eq_zero fun r' _ => ?_
            have hne : (⟨c'.1 * a + r'.1, by nlinarith [c'.2, r'.2]⟩ : Fin (q * a)) ≠ i := by
              intro h
              have hv : c'.1 * a + r'.1 = c.1 * a + r.1 := (congrArg Fin.val h).trans hi_eq.symm
              apply hc'; apply Fin.ext
              have h1 : (c'.1 * a + r'.1) / a = c'.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt r'.2, add_zero]
              have h2 : (c.1 * a + r.1) / a = c.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt r.2, add_zero]
              rw [← h1, hv, h2]
            simp [evalCoord, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        | ⟨1, _⟩ =>
          change g1 (Pi.single j (1 : K)) = (Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single s (1 : K))
          simp only [g1, LinearMap.sum_apply, LinearMap.smulRight_apply]
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single s]
            · have : (⟨c.1 * b + s.1, by nlinarith [c.2, s.2]⟩ : Fin (q * b)) = j := Fin.ext hj_eq
              rw [this]; simp [evalCoord]
            · intro s' _ hs'
              have hne : (⟨c.1 * b + s'.1, by nlinarith [c.2, s'.2]⟩ : Fin (q * b)) ≠ j := by
                intro h; apply hs'; apply Fin.ext
                have hv : c.1 * b + s'.1 = c.1 * b + s.1 := (congrArg Fin.val h).trans hj_eq.symm
                exact Nat.add_left_cancel hv
              simp [evalCoord, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c' _ hc'
            refine Finset.sum_eq_zero fun s' _ => ?_
            have hne : (⟨c'.1 * b + s'.1, by nlinarith [c'.2, s'.2]⟩ : Fin (q * b)) ≠ j := by
              intro h
              have hv : c'.1 * b + s'.1 = c.1 * b + s.1 := (congrArg Fin.val h).trans hj_eq.symm
              apply hc'; apply Fin.ext
              have h1 : (c'.1 * b + s'.1) / b = c'.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt s'.2, add_zero]
              have h2 : (c.1 * b + s.1) / b = c.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt s.2, add_zero]
              rw [← h1, hv, h2]
            simp [evalCoord, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        | ⟨2, _⟩ =>
          let t0 : Fin (a + b) := ⟨r.1 + s.1, by omega⟩
          change g2 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (q * a + q * b)) (1 : K)) =
            (Pi.single c (1 : K)) ⊗ₜ[K] (Pi.single t0 (1 : K))
          simp only [g2, LinearMap.sum_apply, LinearMap.smulRight_apply]
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single t0]
            · have : (⟨c.1 * (a + b) + t0.1, by nlinarith [c.2, t0.2]⟩ : Fin (q * a + q * b)) =
                  ⟨i.1 + j.1, by omega⟩ := Fin.ext hij_eq
              rw [this]; simp [evalCoord]
            · intro t' _ ht'
              have hne : (⟨c.1 * (a + b) + t'.1, by nlinarith [c.2, t'.2]⟩ : Fin (q * a + q * b)) ≠
                  ⟨i.1 + j.1, by omega⟩ := by
                intro h; apply ht'; apply Fin.ext
                have hv : c.1 * (a + b) + t'.1 = c.1 * (a + b) + t0.1 := (congrArg Fin.val h).trans hij_eq.symm
                exact Nat.add_left_cancel hv
              simp [evalCoord, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c' _ hc'
            refine Finset.sum_eq_zero fun t' _ => ?_
            have hne : (⟨c'.1 * (a + b) + t'.1, by nlinarith [c'.2, t'.2]⟩ : Fin (q * a + q * b)) ≠
                ⟨i.1 + j.1, by omega⟩ := by
              intro h
              have hv : c'.1 * (a + b) + t'.1 = c.1 * (a + b) + (r.1 + s.1) :=
                (congrArg Fin.val h).trans hij_eq.symm
              apply hc'; apply Fin.ext
              have h1 : (c'.1 * (a + b) + t'.1) / (a + b) = c'.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < a + b), Nat.div_eq_of_lt t'.2, add_zero]
              have h2 : (c.1 * (a + b) + (r.1 + s.1)) / (a + b) = c.1 := by
                rw [mul_comm, Nat.mul_add_div (by omega : 0 < a + b), Nat.div_eq_of_lt (by omega), add_zero]
              rw [← h1, hv, h2]
            simp [evalCoord, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (fun h => hdiv (h0_iff.mp h)), if_neg hdiv, map_zero]
    simp_rw [hblock]
    -- Reindex `∑ i : Fin (q*a), ∑ j : Fin (q*b)` via `(c, r) ↦ r + a*c` and `(c', s) ↦ s + b*c'`!
    let eA : Fin q × Fin a ≃ Fin (q * a) := finProdFinEquiv
    let eB : Fin q × Fin b ≃ Fin (q * b) := finProdFinEquiv
    rw [← Equiv.sum_comp eA]
    simp_rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
    have hdivA : ∀ (c : Fin q) (r : Fin a), (eA (c, r)).1 / a = c.1 := by
      intro c r
      change (r.1 + a * c.1) / a = c.1
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < a), Nat.div_eq_of_lt r.2, zero_add]
    have hmodA : ∀ (c : Fin q) (r : Fin a), (eA (c, r)).1 % a = r.1 := by
      intro c r
      change (r.1 + a * c.1) % a = r.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hdivB : ∀ (c : Fin q) (s : Fin b), (eB (c, s)).1 / b = c.1 := by
      intro c s
      change (s.1 + b * c.1) / b = c.1
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt s.2, zero_add]
    have hmodB : ∀ (c : Fin q) (s : Fin b), (eB (c, s)).1 % b = s.1 := by
      intro c s
      change (s.1 + b * c.1) % b = s.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have hLHS :
        (∑ c : Fin q, ∑ r : Fin a, ∑ c' : Fin q, ∑ s : Fin b,
          if (eA (c, r)).1 / a = (eB (c', s)).1 / b then
            tprod K (s := target.V) (fun m : Fin 3 =>
              ((Pi.single (⟨(eA (c, r)).1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (eA (c, r)).2 (mul_comm q a))⟩ : Fin q) (1 : K) : (TensorObj.diagObj K 3 q).V m) ⊗ₜ[K]
                (mkVec
                  (Pi.single (⟨(eA (c, r)).1 % a, Nat.mod_lt _ (by omega)⟩ : Fin a) (1 : K))
                  (Pi.single (⟨(eB (c', s)).1 % b, Nat.mod_lt _ (by omega)⟩ : Fin b) (1 : K))
                  (Pi.single (⟨(eA (c, r)).1 % a + (eB (c', s)).1 % b,
                    Nat.add_lt_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))⟩ : Fin (a + b)) (1 : K)) m : (polyMulObj K a b).V m)))
          else 0) =
        ∑ c : Fin q, ∑ r : Fin a, ∑ s : Fin b,
          tprod K (s := target.V) (fun m : Fin 3 =>
            ((Pi.single c (1 : K) : (TensorObj.diagObj K 3 q).V m) ⊗ₜ[K]
              (mkVec (Pi.single r (1 : K)) (Pi.single s (1 : K))
                (Pi.single (⟨r.1 + s.1, by omega⟩ : Fin (a + b)) (1 : K)) m : (polyMulObj K a b).V m))) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hdivA, hdivB, ↓reduceIte, hmodA, hmodB]
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne : c.1 ≠ c'.1 := fun h => hc' (Fin.ext h.symm)
        simp only [hdivA, hdivB, if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS : target.t =
        ∑ c : Fin q, ∑ r : Fin a, ∑ s : Fin b,
          tprod K (s := target.V) (fun m : Fin 3 =>
            ((Pi.single c (1 : K) : (TensorObj.diagObj K 3 q).V m) ⊗ₜ[K]
              (mkVec (Pi.single r (1 : K)) (Pi.single s (1 : K))
                (Pi.single (⟨r.1 + s.1, by omega⟩ : Fin (a + b)) (1 : K)) m : (polyMulObj K a b).V m))) := by
      dsimp only [target, polyMulObj]
      exact kron_t_eq_sum_double (TensorObj.diagObj K 3 q)
        (mkObj K (Fin a → K) (Fin b → K) (Fin (a + b) → K)
          (∑ i : Fin a, ∑ j : Fin b,
            tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
              (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + b)) (1 : K)))))
        Finset.univ Finset.univ Finset.univ
        (fun c _ => (Pi.single c (1 : K) : Fin q → K))
        (fun r s => mkVec (Pi.single r (1 : K)) (Pi.single s (1 : K))
          (Pi.single (⟨r.1 + s.1, by omega⟩ : Fin (a + b)) (1 : K)))
        rfl rfl
    rw [hLHS, hRHS]
  have h1 : φ (TensorQ.toQ target) ≤ φ (TensorQ.toQ ⟨V, C 0⟩) :=
    φ.monotone' ((tensorPreorder_le_toQ _ _).mpr htarget_le)
  have hmul : φ (TensorQ.toQ target) = (q : ℝ) * φ (TensorQ.toQ (polyMulObj K a b)) := by
    change φ (TensorQ.toQ (TensorObj.diagObj K 3 q) * TensorQ.toQ (polyMulObj K a b)) = _
    rw [map_mul]
    have hdiag : TensorQ.toQ (TensorObj.diagObj K 3 q) = ((q : ℕ) : TensorQ K 3) := rfl
    rw [hdiag, map_natCast]
  linarith

/-! ## Step 3: Convergence, positivity, monotonicity, 1-homogeneity, and continuity of `polyProfileVal` -/

private lemma polyProfileVal_bddAbove {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    BddAbove { r : ℝ | ∃ N : ℕ, 1 ≤ N ∧
      r = φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) } := by
  refine ⟨x + y, ?_⟩
  rintro _ ⟨N, hN, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hNpos]
  have hle := phi_polyMulObj_le_add φ ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊
  have hfx : (⌊(N : ℝ) * x⌋₊ : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by positivity)
  have hfy : (⌊(N : ℝ) * y⌋₊ : ℝ) ≤ (N : ℝ) * y := Nat.floor_le (by positivity)
  push_cast at hle
  linarith

private lemma polyProfileVal_tendsto {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ))
      atTop (𝓝 (polyProfileVal φ x y)) := by
  set S : Set ℝ := { r : ℝ | ∃ N : ℕ, 1 ≤ N ∧
    r = φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) }
  have hne : S.Nonempty := ⟨_, 1, le_refl 1, rfl⟩
  have hbdd : BddAbove S := polyProfileVal_bddAbove φ x y (le_of_lt hx) (le_of_lt hy)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r₀, hr₀_mem, hr₀_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) (half_pos hε))
  rcases hr₀_mem with ⟨N₀, hN₀, rfl⟩
  -- Pick `M₁` large enough so `⌊N₀ * M₁ * x⌋ ≥ 1` and `⌊N₀ * M₁ * y⌋ ≥ 1`!
  -- Actually even simpler: pick `N₁ ≥ N₀` by scaling `(N₀, x, y)`:
  -- If `⌊N₀ * x⌋ = 0` or `⌊N₀ * y⌋ = 0`, then `polyMulObj = 0`, so `r₀ = 0`, while for large `N`, `g N ≥ 0`!
  set a₀ := ⌊(N₀ : ℝ) * x⌋₊
  set b₀ := ⌊(N₀ : ℝ) * y⌋₊
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  by_cases hab : 1 ≤ a₀ ∧ 1 ≤ b₀
  · have hr₀_nn : 0 ≤ φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ) :=
      div_nonneg (phi_nonneg φ _) (le_of_lt hN₀pos)
    obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (2 * (N₀ : ℝ) * (x + y) / ε + (N₀ : ℝ))
    refine ⟨max K_nat (2 * N₀), fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle_sup : φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) ≤ sSup S :=
      le_csSup hbdd ⟨N, hN1, rfl⟩
    set q := N / N₀
    have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
    have hqa : q * a₀ ≤ ⌊(N : ℝ) * x⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : (a₀ : ℝ) ≤ (N₀ : ℝ) * x := Nat.floor_le (by positivity)
      have h2 : (q * N₀ : ℕ) ≤ N := Nat.div_mul_le_self N N₀
      have h2' : (q : ℝ) * (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      calc ((q * a₀ : ℕ) : ℝ) = (q : ℝ) * (a₀ : ℝ) := by push_cast; rfl
        _ ≤ (q : ℝ) * ((N₀ : ℝ) * x) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((q : ℝ) * (N₀ : ℝ)) * x := by ring
        _ ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_right h2' (le_of_lt hx)
    have hqb : q * b₀ ≤ ⌊(N : ℝ) * y⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : (b₀ : ℝ) ≤ (N₀ : ℝ) * y := Nat.floor_le (by positivity)
      have h2 : (q * N₀ : ℕ) ≤ N := Nat.div_mul_le_self N N₀
      have h2' : (q : ℝ) * (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
      calc ((q * b₀ : ℕ) : ℝ) = (q : ℝ) * (b₀ : ℝ) := by push_cast; rfl
        _ ≤ (q : ℝ) * ((N₀ : ℝ) * y) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((q : ℝ) * (N₀ : ℝ)) * y := by ring
        _ ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_right h2' (le_of_lt hy)
    have hsup_step : (q : ℝ) * φ (TensorQ.toQ (polyMulObj K a₀ b₀)) ≤
        φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) :=
      (phi_polyMulObj_supermul φ hq1 hab.1 hab.2).trans
        (φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_mono hqa hqb)))
    have hqN_gap : (N : ℝ) - (N₀ : ℝ) ≤ (q : ℝ) * (N₀ : ℝ) := by
      have hmod : N = N % N₀ + N₀ * q := (Nat.mod_add_div N N₀).symm
      have hlt : N % N₀ < N₀ := Nat.mod_lt N (by omega)
      have hnat : N ≤ q * N₀ + N₀ := by nlinarith
      have : (N : ℝ) ≤ (q : ℝ) * (N₀ : ℝ) + (N₀ : ℝ) := by exact_mod_cast hnat
      linarith
    have hr₀_le_xy : φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ) ≤ x + y :=
      le_csSup hbdd ⟨N₀, hN₀, rfl⟩ |>.trans (csSup_le hne fun _ ⟨M, hM, hm⟩ => by
        rw [hm]
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        rw [div_le_iff₀ hMpos]
        have h1 := phi_polyMulObj_le_add φ ⌊(M : ℝ) * x⌋₊ ⌊(M : ℝ) * y⌋₊
        have h2 : (⌊(M : ℝ) * x⌋₊ : ℝ) ≤ (M : ℝ) * x := Nat.floor_le (by positivity)
        have h3 : (⌊(M : ℝ) * y⌋₊ : ℝ) ≤ (M : ℝ) * y := Nat.floor_le (by positivity)
        push_cast at h1; linarith)
    have hlow : φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ) - ε / 2 <
        φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) := by
      have h1 : ((q : ℝ) * (N₀ : ℝ) / (N : ℝ)) * (φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ)) ≤
          φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) := by
        have heq : ((q : ℝ) * (N₀ : ℝ) / (N : ℝ)) * (φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ)) =
            ((q : ℝ) * φ (TensorQ.toQ (polyMulObj K a₀ b₀))) / (N : ℝ) := by
          field_simp [ne_of_gt hN₀pos, ne_of_gt hNpos]
        rw [heq]
        exact div_le_div_of_nonneg_right hsup_step (le_of_lt hNpos)
      have h2 : (1 - (N₀ : ℝ) / (N : ℝ)) * (φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ)) ≤
          ((q : ℝ) * (N₀ : ℝ) / (N : ℝ)) * (φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hr₀_nn
        have : 1 - (N₀ : ℝ) / (N : ℝ) = ((N : ℝ) - (N₀ : ℝ)) / (N : ℝ) := by
          field_simp [ne_of_gt hNpos]
        rw [this]
        exact div_le_div_of_nonneg_right hqN_gap (le_of_lt hNpos)
      have h3 : (N₀ : ℝ) / (N : ℝ) * (x + y) < ε / 2 := by
        have hNK : (K_nat : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
        have hNgt : 2 * (N₀ : ℝ) * (x + y) / ε < (N : ℝ) := by linarith
        rw [div_lt_iff₀ hε] at hNgt
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h4 : (N₀ : ℝ) / (N : ℝ) * (φ (TensorQ.toQ (polyMulObj K a₀ b₀)) / (N₀ : ℝ)) ≤
          (N₀ : ℝ) / (N : ℝ) * (x + y) :=
        mul_le_mul_of_nonneg_left hr₀_le_xy (by positivity)
      linarith
    have hP_eq : polyProfileVal φ x y = sSup S := rfl
    rw [hP_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · -- If `a₀ = 0` or `b₀ = 0`, `polyMulObj K a₀ b₀` is the zero tensor, so `r₀ = 0`.
    have hzero : (polyMulObj K a₀ b₀).t = 0 := by
      have h0 : a₀ = 0 ∨ b₀ = 0 := by omega
      rcases h0 with ha0 | hb0
      · show ∑ i : Fin a₀, _ = 0; rw [ha0]; exact Fin.sum_univ_zero _
      · show ∑ i : Fin a₀, ∑ j : Fin b₀, _ = 0
        rw [hb0]; exact Finset.sum_eq_zero fun _ _ => Fin.sum_univ_zero _
    have htoQ0 : TensorQ.toQ (polyMulObj K a₀ b₀) = 0 := by
      apply Quotient.sound
      refine ⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 0, ?_⟩⟩
      · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[K] _)) (TensorObj.zeroObj (K := K) (d := 3)).t =
          (polyMulObj K a₀ b₀).t
        have hz0 : (TensorObj.zeroObj (K := K) (d := 3)).t = 0 := rfl
        rw [hz0, map_zero, hzero]
      · show PiTensorProduct.map (fun _ => (0 : _ →ₗ[K] _)) (polyMulObj K a₀ b₀).t =
          (TensorObj.zeroObj (K := K) (d := 3)).t
        have hz0 : (TensorObj.zeroObj (K := K) (d := 3)).t = 0 := rfl
        rw [hzero, map_zero, hz0]
    rw [htoQ0, map_zero, zero_div] at hr₀_gt
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle_sup : φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) ≤ sSup S :=
      le_csSup hbdd ⟨N, hN, rfl⟩
    have hnn : 0 ≤ φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) :=
      div_nonneg (phi_nonneg φ _) (le_of_lt hNpos)
    have hP_eq : polyProfileVal φ x y = sSup S := rfl
    rw [hP_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith

private lemma polyProfileVal_pos {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    0 < polyProfileVal φ x y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (1 / x) (1 / y)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have : (1 : ℕ) < N := by exact_mod_cast this
    omega
  have hNx : 1 ≤ ⌊(N : ℝ) * x⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : 1 / x < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have := (div_lt_iff₀ hx).mp h1
    push_cast; linarith
  have hNy : 1 ≤ ⌊(N : ℝ) * y⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : 1 / y < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have := (div_lt_iff₀ hy).mp h1
    push_cast; linarith
  have h1le : (1 : ℝ) ≤ φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) := by
    have h := φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (oneObj_restrict_polyMulObj (K := K) hNx hNy))
    have h1 : TensorQ.toQ (TensorObj.oneObj (K := K) (d := 3)) = 1 := rfl
    rwa [h1, map_one] at h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbdd := polyProfileVal_bddAbove φ x y (le_of_lt hx) (le_of_lt hy)
  have hle : φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) ≤
      polyProfileVal φ x y := le_csSup hbdd ⟨N, hN1, rfl⟩
  have hpos : 0 < (1 : ℝ) / (N : ℝ) := div_pos zero_lt_one hNpos
  have hdiv : (1 : ℝ) / (N : ℝ) ≤ φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) / (N : ℝ) :=
    div_le_div_of_nonneg_right h1le (le_of_lt hNpos)
  linarith

private lemma polyProfileVal_mono {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    {x x' y y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx' : x ≤ x') (hyy' : y ≤ y') :
    polyProfileVal φ x y ≤ polyProfileVal φ x' y' := by
  have hbdd := polyProfileVal_bddAbove φ x' y' (le_trans hx hxx') (le_trans hy hyy')
  refine csSup_le ⟨_, 1, le_refl 1, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : ⌊(N : ℝ) * x⌋₊ ≤ ⌊(N : ℝ) * x'⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hxx' (le_of_lt hNpos))
  have hb : ⌊(N : ℝ) * y⌋₊ ≤ ⌊(N : ℝ) * y'⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hyy' (le_of_lt hNpos))
  have h1 : φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) ≤
      φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * x'⌋₊ ⌊(N : ℝ) * y'⌋₊)) :=
    φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_mono ha hb))
  exact (div_le_div_of_nonneg_right h1 (le_of_lt hNpos)).trans (le_csSup hbdd ⟨N, hN, rfl⟩)

private lemma polyProfileVal_hom_rat {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    polyProfileVal φ (((p : ℝ) / (q : ℝ)) * x) (((p : ℝ) / (q : ℝ)) * y) =
      ((p : ℝ) / (q : ℝ)) * polyProfileVal φ x y := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL : Tendsto (fun M : ℕ =>
      φ (TensorQ.toQ (polyMulObj K ⌊((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * x)⌋₊
        ⌊((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * y)⌋₊)) / ((q * M : ℕ) : ℝ))
      atTop (𝓝 (polyProfileVal φ (((p : ℝ) / (q : ℝ)) * x) (((p : ℝ) / (q : ℝ)) * y))) :=
    (polyProfileVal_tendsto φ (mul_pos (div_pos hp_pos hq_pos) hx)
      (mul_pos (div_pos hp_pos hq_pos) hy)).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left q h)
        (fun b => ⟨b, by nlinarith⟩))
  have hR : Tendsto (fun M : ℕ =>
      ((p : ℝ) / (q : ℝ)) * (φ (TensorQ.toQ (polyMulObj K ⌊((p * M : ℕ) : ℝ) * x⌋₊
        ⌊((p * M : ℕ) : ℝ) * y⌋₊)) / ((p * M : ℕ) : ℝ)))
      atTop (𝓝 (((p : ℝ) / (q : ℝ)) * polyProfileVal φ x y)) :=
    ((polyProfileVal_tendsto φ hx hy).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left p h)
        (fun b => ⟨b, by nlinarith⟩))).const_mul _
  have heq : (fun M : ℕ =>
      φ (TensorQ.toQ (polyMulObj K ⌊((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * x)⌋₊
        ⌊((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * y)⌋₊)) / ((q * M : ℕ) : ℝ)) =ᶠ[atTop]
      (fun M : ℕ =>
      ((p : ℝ) / (q : ℝ)) * (φ (TensorQ.toQ (polyMulObj K ⌊((p * M : ℕ) : ℝ) * x⌋₊
        ⌊((p * M : ℕ) : ℝ) * y⌋₊)) / ((p * M : ℕ) : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1 : ((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * x) = ((p * M : ℕ) : ℝ) * x := by
      push_cast; field_simp [ne_of_gt hq_pos]
    have h2 : ((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * y) = ((p * M : ℕ) : ℝ) * y := by
      push_cast; field_simp [ne_of_gt hq_pos]
    rw [h1, h2]
    push_cast
    field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos, ne_of_gt hMpos]
  exact tendsto_nhds_unique (hL.congr' heq) hR

private lemma polyProfileVal_hom {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    polyProfileVal φ (c * x) (c * y) = c * polyProfileVal φ x y := by
  have hP_pos : 0 < polyProfileVal φ x y := polyProfileVal_pos φ hx hy
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set δ := (polyProfileVal φ (c * x) (c * y) - c * polyProfileVal φ x y) / polyProfileVal φ x y
    have hδ : 0 < δ := div_pos (by linarith) hP_pos
    obtain ⟨r, hcr, hrc⟩ := exists_rat_btwn (show c < c + δ / 2 by linarith)
    have hr_pos : (0 : ℚ) < r := by
      have : (0 : ℝ) < (r : ℝ) := lt_trans hc hcr
      exact_mod_cast this
    have hp : 1 ≤ r.num.toNat := by
      have : 0 < r.num := Rat.num_pos.mpr hr_pos
      omega
    have hq : 1 ≤ r.den := r.pos
    have hr_eq : ((r.num.toNat : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hr_pos))
      rw [Rat.cast_def]
      congr 1; exact_mod_cast hnum
    have hmono := polyProfileVal_mono φ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_of_lt hcr) (le_of_lt hx))
      (mul_le_mul_of_nonneg_right (le_of_lt hcr) (le_of_lt hy))
    rw [← hr_eq, polyProfileVal_hom_rat φ hp hq hx hy, hr_eq] at hmono
    have hbound : (r : ℝ) * polyProfileVal φ x y < polyProfileVal φ (c * x) (c * y) := by
      have : (c + δ / 2) * polyProfileVal φ x y < polyProfileVal φ (c * x) (c * y) := by
        have : δ * polyProfileVal φ x y = polyProfileVal φ (c * x) (c * y) - c * polyProfileVal φ x y :=
          div_mul_cancel₀ _ (ne_of_gt hP_pos)
        linarith
      nlinarith
    linarith
  · by_contra hlt
    push Not at hlt
    set δ := (c * polyProfileVal φ x y - polyProfileVal φ (c * x) (c * y)) / polyProfileVal φ x y
    have hδ : 0 < δ := div_pos (by linarith) hP_pos
    obtain ⟨r, hrc1, hrc2⟩ := exists_rat_btwn (show max (c / 2) (c - δ / 2) < c by
      apply max_lt <;> linarith)
    have hr_pos_R : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_left _ _)) hrc1
    have hr_pos : (0 : ℚ) < r := by exact_mod_cast hr_pos_R
    have hp : 1 ≤ r.num.toNat := by
      have : 0 < r.num := Rat.num_pos.mpr hr_pos
      omega
    have hq : 1 ≤ r.den := r.pos
    have hr_eq : ((r.num.toNat : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      have hnum : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (le_of_lt (Rat.num_pos.mpr hr_pos))
      rw [Rat.cast_def]
      congr 1; exact_mod_cast hnum
    have hmono := polyProfileVal_mono φ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_of_lt hrc2) (le_of_lt hx))
      (mul_le_mul_of_nonneg_right (le_of_lt hrc2) (le_of_lt hy))
    rw [← hr_eq, polyProfileVal_hom_rat φ hp hq hx hy, hr_eq] at hmono
    have hgt : c - δ / 2 < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hrc1
    have hbound : polyProfileVal φ (c * x) (c * y) < (r : ℝ) * polyProfileVal φ x y := by
      have : δ * polyProfileVal φ x y = c * polyProfileVal φ x y - polyProfileVal φ (c * x) (c * y) :=
        div_mul_cancel₀ _ (ne_of_gt hP_pos)
      nlinarith
    linarith

private lemma polyProfileVal_swap10 {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) (x y : ℝ) :
    polyProfileVal (permPoint φ (Equiv.swap 1 0)) x y = polyProfileVal φ y x := by
  unfold polyProfileVal
  congr 1; ext r
  constructor <;> rintro ⟨N, hN, rfl⟩ <;> refine ⟨N, hN, ?_⟩
  · congr 1
    change φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap 1 0) (polyMulObj K _ _))) = _
    have hq : TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) =
        TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * y⌋₊ ⌊(N : ℝ) * x⌋₊) :=
      Quotient.sound (permObj_swap10_polyMulObj (K := K) _ _)
    rw [hq]
  · congr 1
    change _ = φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap 1 0) (polyMulObj K _ _)))
    have hq : TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 0) (polyMulObj K ⌊(N : ℝ) * x⌋₊ ⌊(N : ℝ) * y⌋₊)) =
        TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * y⌋₊ ⌊(N : ℝ) * x⌋₊) :=
      Quotient.sound (permObj_swap10_polyMulObj (K := K) _ _)
    rw [hq]

private lemma continuousOn_polyF {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    ContinuousOn (polyF φ) (Set.Ioi 0) := by
  have hcontP : ContinuousOn (fun t : ℝ => polyProfileVal φ 1 t) (Set.Ioi 0) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have ht_pos : 0 < t := ht
    have hP_pos : 0 < polyProfileVal φ 1 t := polyProfileVal_pos φ zero_lt_one ht_pos
    set η := min (1 / 2) (ε / (2 * polyProfileVal φ 1 t))
    have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
    have hη_le : η ≤ 1 / 2 := min_le_left _ _
    refine ⟨η * t / 2, by positivity, fun s hs hdist => ?_⟩
    have hst1 : t / (1 + η) ≤ s := by
      rw [Real.dist_eq, abs_lt] at hdist
      have h1 : t - η * t / 2 < s := by linarith
      have h2 : t / (1 + η) ≤ t - η * t / 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + η)]
        nlinarith
      linarith
    have hst2 : s ≤ (1 + η) * t := by
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hup : polyProfileVal φ 1 s ≤ (1 + η) * polyProfileVal φ 1 t := by
      have h1 : polyProfileVal φ 1 s ≤ polyProfileVal φ ((1 + η) * 1) ((1 + η) * t) := by
        simpa [mul_one] using polyProfileVal_mono φ zero_le_one (le_of_lt (show 0 < s from hs))
          (by linarith : (1 : ℝ) ≤ 1 + η) hst2
      rwa [polyProfileVal_hom φ (by linarith) zero_lt_one ht_pos] at h1
    have hlo : polyProfileVal φ 1 t / (1 + η) ≤ polyProfileVal φ 1 s := by
      have hst1' : (1 + η)⁻¹ * t ≤ s := by rwa [← div_eq_inv_mul]
      have h1 := polyProfileVal_mono φ (by positivity) (by positivity)
        (show (1 + η)⁻¹ * 1 ≤ 1 by rw [mul_one]; exact inv_le_one_of_one_le₀ (by linarith)) hst1'
      rw [polyProfileVal_hom φ (inv_pos.mpr (by linarith)) zero_lt_one ht_pos,
        ← div_eq_inv_mul] at h1
      exact h1
    have hgap1 : (1 + η) * polyProfileVal φ 1 t - polyProfileVal φ 1 t < ε := by
      have h1 : η ≤ ε / (2 * polyProfileVal φ 1 t) := min_le_right _ _
      have h2 : η * (2 * polyProfileVal φ 1 t) ≤ ε := (le_div_iff₀ (by linarith)).mp h1
      linarith
    have hgap2 : polyProfileVal φ 1 t - polyProfileVal φ 1 t / (1 + η) < ε := by
      have h1 : polyProfileVal φ 1 t - polyProfileVal φ 1 t / (1 + η) =
          η / (1 + η) * polyProfileVal φ 1 t := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + η)]; ring
      rw [h1]
      have h2 : η / (1 + η) ≤ η := div_le_self (le_of_lt hη_pos) (by linarith)
      have h3 : η * polyProfileVal φ 1 t ≤ ε / 2 := by
        have := (le_div_iff₀ (by linarith : 0 < 2 * polyProfileVal φ 1 t)).mp (min_le_right _ _ : η ≤ _)
        linarith
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact hcontP.rpow_const fun t ht => Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one ht))

/-! ## Step 4: General 2-block filtration degeneration + shared-leg sum bound -/

/-- General two-block filtration degeneration on modes `1` and `2` sharing mode `0`:
if `V1 ≃ V1a × V1b` and `V2 ≃ V2a × V2b` satisfy `map (id, p1a_proj, p2b_proj) t = 0`
(so the `a → b` cross-block vanishes), then
`φ(t_{aa})^(1/θ₃) + φ(t_{bb})^(1/θ₃) ≤ φ(t)^(1/θ₃)`. -/
private lemma filtration_split_bound {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₃ : 0 < (mmTensorData K).θ₃ φ)
    {V0 V1a V1b V2a V2b : Type u}
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1a] [Module K V1a] [Module.Finite K V1a]
    [AddCommGroup V1b] [Module K V1b] [Module.Finite K V1b]
    [AddCommGroup V2a] [Module K V2a] [Module.Finite K V2a]
    [AddCommGroup V2b] [Module K V2b] [Module.Finite K V2b]
    (t : PiTensorProduct K (mkSpaces V0 (V1a × V1b) (V2a × V2b)))
    (taa : PiTensorProduct K (mkSpaces V0 V1a V2a))
    (tbb : PiTensorProduct K (mkSpaces V0 V1b V2b))
    (hvanish : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2b s)) t = 0)
    (htaa : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.fst K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2a s)) t = taa)
    (htbb : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.snd K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1b V2b s)) t = tbb) :
    (φ (TensorQ.toQ (mkObj K V0 V1a V2a taa))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
    (φ (TensorQ.toQ (mkObj K V0 V1b V2b tbb))) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
    (φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t))) ^ (((mmTensorData K).θ₃ φ)⁻¹) := by
  let V := mkSpaces V0 (V1a × V1b) (V2a × V2b)
  let e1a : (V1a × V1b) →ₗ[K] (V1a × V1b) := LinearMap.inl K V1a V1b ∘ₗ LinearMap.fst K V1a V1b
  let e1b : (V1a × V1b) →ₗ[K] (V1a × V1b) := LinearMap.inr K V1a V1b ∘ₗ LinearMap.snd K V1a V1b
  let e2a : (V2a × V2b) →ₗ[K] (V2a × V2b) := LinearMap.inl K V2a V2b ∘ₗ LinearMap.fst K V2a V2b
  let e2b : (V2a × V2b) →ₗ[K] (V2a × V2b) := LinearMap.inr K V2a V2b ∘ₗ LinearMap.snd K V2a V2b
  let blk (p1 : (V1a × V1b) →ₗ[K] (V1a × V1b)) (p2 : (V2a × V2b) →ₗ[K] (V2a × V2b)) :
      PiTensorProduct K V →ₗ[K] PiTensorProduct K V :=
    PiTensorProduct.map (fun s : Fin 3 => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => p1
      | ⟨2, _⟩ => p2)
  have hba_zero : blk e1a e2b t = 0 := by
    let inc : ∀ s : Fin 3, mkSpaces V0 V1a V2b s →ₗ[K] V s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.inl K V1a V1b
      | ⟨2, _⟩ => LinearMap.inr K V2a V2b
    let proj : ∀ s : Fin 3, V s →ₗ[K] mkSpaces V0 V1a V2b s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b
    have hcomp : (fun s : Fin 3 => match s with
        | ⟨0, _⟩ => (LinearMap.id : V0 →ₗ[K] V0)
        | ⟨1, _⟩ => e1a
        | ⟨2, _⟩ => e2b) = (fun s => inc s ∘ₗ proj s) := by
      funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    show PiTensorProduct.map _ t = 0
    rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, hvanish, map_zero]
  let C0 : PiTensorProduct K V := (shared0Add taa tbb).t
  let C1 : PiTensorProduct K V := blk e1b e2a t
  let C : Fin 2 → PiTensorProduct K V := fun k => match k with | ⟨0, _⟩ => C0 | ⟨1, _⟩ => C1
  have hC0_eq : C0 = blk e1a e2a t + blk e1b e2b t := by
    let inc1 : ∀ s : Fin 3, mkSpaces V0 V1a V2a s →ₗ[K] V s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.inl K V1a V1b | ⟨2, _⟩ => LinearMap.inl K V2a V2b
    let proj1 : ∀ s : Fin 3, V s →ₗ[K] mkSpaces V0 V1a V2a s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.fst K V1a V1b | ⟨2, _⟩ => LinearMap.fst K V2a V2b
    let inc2 : ∀ s : Fin 3, mkSpaces V0 V1b V2b s →ₗ[K] V s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.inr K V1a V1b | ⟨2, _⟩ => LinearMap.inr K V2a V2b
    let proj2 : ∀ s : Fin 3, V s →ₗ[K] mkSpaces V0 V1b V2b s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.snd K V1a V1b | ⟨2, _⟩ => LinearMap.snd K V2a V2b
    show PiTensorProduct.map inc1 taa + PiTensorProduct.map inc2 tbb = _
    rw [← htaa, ← htbb]
    change PiTensorProduct.map inc1 (PiTensorProduct.map proj1 t) +
         PiTensorProduct.map inc2 (PiTensorProduct.map proj2 t) = _
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    dsimp only [blk]
    congr 1
    · congr 2; funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    · congr 2; funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  -- For every `ε ≠ 0`, scaling `(e1a + ε e1b)` on mode 1 and `(e2a + ε⁻¹ e2b)` on mode 2 gives `C0 + ε C1`!
  have hdegen : ∀ ε : K, ε ≠ 0 →
      φ (TensorQ.toQ ⟨V, ∑ k : Fin 2, ε ^ (k : ℕ) • C k⟩) ≤
        φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t)) := by
    intro ε hε
    let fε : ∀ s : Fin 3, V s →ₗ[K] V s := fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => e1a + ε • e1b
      | ⟨2, _⟩ => e2a + ε⁻¹ • e2b
    refine φ.monotone' ((tensorPreorder_le_toQ _ _).mpr ⟨fε, ?_⟩)
    have hlin : ∀ z : PiTensorProduct K V,
        PiTensorProduct.map fε z =
          blk e1a e2a z + ε⁻¹ • blk e1a e2b z + ε • blk e1b e2a z + blk e1b e2b z := by
      intro z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod cz vz =>
        simp only [map_smul, PiTensorProduct.map_tprod]
        rw [smul_comm ε⁻¹ cz, smul_comm ε cz, ← smul_add, ← smul_add, ← smul_add]
        congr 1
        have hstep1 : tprod K (fun s => fε s (vz s)) =
            tprod K (Function.update (fun s => fε s (vz s)) 1 (e1a (vz 1))) +
            ε • tprod K (Function.update (fun s => fε s (vz s)) 1 (e1b (vz 1))) := by
          have heq : (fun s => fε s (vz s)) =
              Function.update (fun s => fε s (vz s)) 1 (e1a (vz 1) + ε • e1b (vz 1)) := by
            funext s; fin_cases s <;> simp [fε]
          conv_lhs => rw [heq]
          rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul]
        have hsplit2 : ∀ (u1 : V 1),
            tprod K (Function.update (fun s => fε s (vz s)) 1 u1) =
              tprod K (mkVec (vz 0) u1 (e2a (vz 2))) +
              ε⁻¹ • tprod K (mkVec (vz 0) u1 (e2b (vz 2))) := by
          intro u1
          let g := Function.update (fun s => fε s (vz s)) 1 u1
          have hg : g = Function.update g 2 (e2a (vz 2) + ε⁻¹ • e2b (vz 2)) := by
            funext s; fin_cases s <;> simp [g, fε]
          change tprod K g = _
          conv_lhs => rw [hg]
          rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul]
          congr 1
          · congr 1; funext s; fin_cases s <;> simp [g, fε, mkVec]
          · congr 1; congr 1; funext s; fin_cases s <;> simp [g, fε, mkVec]
        rw [hstep1, hsplit2 (e1a (vz 1)), hsplit2 (e1b (vz 1)), smul_add, smul_smul,
          mul_inv_cancel₀ hε, one_smul]
        have h1 : blk e1a e2a (tprod K vz) = tprod K (mkVec (vz 0) (e1a (vz 1)) (e2a (vz 2))) := by
          simp only [blk, PiTensorProduct.map_tprod]; congr 1; funext s; fin_cases s <;> rfl
        have h2 : blk e1a e2b (tprod K vz) = tprod K (mkVec (vz 0) (e1a (vz 1)) (e2b (vz 2))) := by
          simp only [blk, PiTensorProduct.map_tprod]; congr 1; funext s; fin_cases s <;> rfl
        have h3 : blk e1b e2a (tprod K vz) = tprod K (mkVec (vz 0) (e1b (vz 1)) (e2a (vz 2))) := by
          simp only [blk, PiTensorProduct.map_tprod]; congr 1; funext s; fin_cases s <;> rfl
        have h4 : blk e1b e2b (tprod K vz) = tprod K (mkVec (vz 0) (e1b (vz 1)) (e2b (vz 2))) := by
          simp only [blk, PiTensorProduct.map_tprod]; congr 1; funext s; fin_cases s <;> rfl
        rw [h1, h2, h3, h4]; abel
      | add x y ihx ihy =>
        simp only [map_add, smul_add, ihx, ihy]; abel
    show PiTensorProduct.map fε t = ∑ k : Fin 2, ε ^ (k : ℕ) • C k
    rw [hlin t, hba_zero, smul_zero, add_zero, Fin.sum_univ_two]
    simp only [C, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, hC0_eq, C1]
    abel
  have hC0_le := SimpleOmega94.spectrum_poly_degeneration φ V 1 C
    (φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t))) hdegen
  have hshared := SimpleOmega94.shared_leg_sum_bound φ hθ₃ taa tbb
  have hmono := Real.rpow_le_rpow (phi_nonneg φ _) hC0_le (le_of_lt (inv_pos.mpr hθ₃))
  exact hshared.trans hmono

/-! ## Step 5: Concavity of `polyF φ` via filtration on `polyMulObj K a m ⊗ MMObj K 1 1 2` -/

private lemma polyMulObj_midpoint_bound {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₃ : 0 < (mmTensorData K).θ₃ φ) {a m r : ℕ} (hrm : r ≤ m) :
    (φ (TensorQ.toQ (polyMulObj K a (m - r)))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
    (φ (TensorQ.toQ (polyMulObj K a (m + r)))) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
    2 * (φ (TensorQ.toQ (polyMulObj K a m))) ^ (((mmTensorData K).θ₃ φ)⁻¹) := by
  -- Build a tensor `t` in `mkSpaces (Fin a → K) ((Fin (m-r) → K) × (Fin (m+r) → K)) ((Fin (a+m-r) → K) × (Fin (a+m+r) → K))`
  -- isomorphic to `polyMulObj K a m ⊗ MMObj K 1 1 2`!
  let V0 := Fin a → K
  let V1a := Fin (m - r) → K
  let V1b := Fin (m + r) → K
  let V2a := Fin (a + (m - r)) → K
  let V2b := Fin (a + (m + r)) → K
  -- Coordinate maps from `polyMulObj K a m ⊗ MMObj K 1 1 2` into `mkSpaces V0 (V1a × V1b) (V2a × V2b)`:
  let h0 : ((Fin a → K) ⊗[K] (Fin 1 × Fin 1 → K)) →ₗ[K] V0 :=
    (TensorProduct.rid K V0).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (LinearMap.proj ((0 : Fin 1), (0 : Fin 1)))
  -- Mode 2: `(h_0, h_1) ↦ (h_0|_{< a+m-r}, x^r h_0 - h_1)`
  let p2a_0 : (Fin (a + m) → K) →ₗ[K] V2a :=
    { toFun := fun g j => g ⟨j.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p2b_0 : (Fin (a + m) → K) →ₗ[K] V2b :=
    { toFun := fun g k => if h : r ≤ k.1 then g ⟨k.1 - r, by omega⟩ else 0
      map_add' := fun x y => by ext k; by_cases h : r ≤ k.1 <;> simp [V2b, h]
      map_smul' := fun c x => by ext k; by_cases h : r ≤ k.1 <;> simp [V2b, h] }
  let p2b_1 : (Fin (a + m) → K) →ₗ[K] V2b :=
    { toFun := fun g k => if h : k.1 < a + m then -g ⟨k.1, h⟩ else 0
      map_add' := fun x y => by ext k; by_cases h : k.1 < a + m <;> simp [V2b, h]; ring
      map_smul' := fun c x => by ext k; by_cases h : k.1 < a + m <;> simp [V2b, h] }
  let h2 : ((Fin (a + m) → K) ⊗[K] (Fin 2 × Fin 1 → K)) →ₗ[K] (V2a × V2b) :=
    TensorProduct.lift
      { toFun := fun g =>
          { toFun := fun c =>
              (c (0, 0) • p2a_0 g, c (0, 0) • p2b_0 g + c (1, 0) • p2b_1 g)
            map_add' := fun x y => Prod.ext
              (by ext k; simp only [V2a, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
              (by ext k; simp only [V2b, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
            map_smul' := fun s x => Prod.ext
              (by ext k; simp only [V2a, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
              (by ext k; simp only [V2b, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
        map_add' := fun x y => by
          apply LinearMap.ext; intro c; apply Prod.ext
          · ext k; simp only [V2a, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
              map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · ext k; simp only [V2b, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
              map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun s x => by
          apply LinearMap.ext; intro c; apply Prod.ext
          · ext k; simp only [V2a, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
              map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
          · ext k; simp only [V2b, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
              map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- Mode 1: `p1a(e_j^(0)) = e_j (j < m-r)`, `p1a(e_k^(1)) = e_{k-r} (r ≤ k)`,
  -- `p1b(e_j^(0)) = e_{j+r} (m-r ≤ j)`, `p1b(e_k^(1)) = -e_k`.
  let q1a_0 : (Fin m → K) →ₗ[K] V1a :=
    { toFun := fun g j => g ⟨j.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let q1a_1 : (Fin m → K) →ₗ[K] V1a :=
    { toFun := fun g j => g ⟨j.1 + r, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let q1b_0 : (Fin m → K) →ₗ[K] V1b :=
    { toFun := fun g k => if h : m ≤ k.1 then g ⟨k.1 - r, by omega⟩ else 0
      map_add' := fun x y => by ext k; by_cases h : m ≤ k.1 <;> simp [V1b, h]
      map_smul' := fun c x => by ext k; by_cases h : m ≤ k.1 <;> simp [V1b, h] }
  let q1b_1 : (Fin m → K) →ₗ[K] V1b :=
    { toFun := fun g k => if h : k.1 < m then -g ⟨k.1, h⟩ else 0
      map_add' := fun x y => by ext k; by_cases h : k.1 < m <;> simp [V1b, h]; ring
      map_smul' := fun c x => by ext k; by_cases h : k.1 < m <;> simp [V1b, h] }
  let H1 : ((Fin m → K) ⊗[K] (Fin 1 × Fin 2 → K)) →ₗ[K] (V1a × V1b) :=
    TensorProduct.lift
      { toFun := fun g =>
          { toFun := fun c =>
              (c (0, 0) • q1a_0 g + c (0, 1) • q1a_1 g, c (0, 0) • q1b_0 g + c (0, 1) • q1b_1 g)
            map_add' := fun x y => Prod.ext
              (by ext k; simp only [V1a, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
              (by ext k; simp only [V1b, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
            map_smul' := fun s x => Prod.ext
              (by ext k; simp only [V1a, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
              (by ext k; simp only [V1b, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
        map_add' := fun x y => by
          apply LinearMap.ext; intro c; apply Prod.ext
          · ext k; simp only [V1a, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
              map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · ext k; simp only [V1b, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add,
              map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun s x => by
          apply LinearMap.ext; intro c; apply Prod.ext
          · ext k; simp only [V1a, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
              map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
          · ext k; simp only [V1b, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd,
              map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let polyObj : TensorObj K 3 :=
    mkObj K (Fin a → K) (Fin m → K) (Fin (a + m) → K)
      (∑ i : Fin a, ∑ j : Fin m,
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K))))
  let mm2Obj : TensorObj K 3 :=
    mkObj K (Fin 1 × Fin 1 → K) (Fin 1 × Fin 2 → K) (Fin 2 × Fin 1 → K)
      (∑ k : Fin 2, tprod K (mkVec
        (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K) : Fin 1 × Fin 1 → K)
        (Pi.single ((0 : Fin 1), k) (1 : K) : Fin 1 × Fin 2 → K)
        (Pi.single (k, (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K)))
  let srcObj : TensorObj K 3 := TensorObj.kron polyObj mm2Obj
  let H : ∀ s : Fin 3, srcObj.V s →ₗ[K] mkSpaces V0 (V1a × V1b) (V2a × V2b) s := fun s =>
    match s with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => H1
    | ⟨2, _⟩ => h2
  obtain ⟨t, ht_def⟩ : ∃ t : PiTensorProduct K (mkSpaces V0 (V1a × V1b) (V2a × V2b)),
      t = PiTensorProduct.map H srcObj.t := ⟨_, rfl⟩
  have ht_le : φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t)) ≤
      φ (TensorQ.toQ srcObj) := by
    rw [ht_def]; exact φ.monotone' ((tensorPreorder_le_toQ _ _).mpr ⟨H, rfl⟩)
  -- Expand `srcObj.t = ∑ i, ∑ j, (term0 i j + term1 i j)`!
  have hsrc_exp : t =
      ∑ i : Fin a, ∑ j : Fin m,
        (tprod K (mkVec (Pi.single i (1 : K) : V0)
            (q1a_0 (Pi.single j (1 : K)), q1b_0 (Pi.single j (1 : K)))
            (p2a_0 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K)),
             p2b_0 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K)))) +
         tprod K (mkVec (Pi.single i (1 : K) : V0)
            (q1a_1 (Pi.single j (1 : K)), q1b_1 (Pi.single j (1 : K)))
            ((0 : V2a), p2b_1 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K))))) := by
    rw [ht_def]
    let mm2Vec (k : Fin 2) : ∀ s : Fin 3, mm2Obj.V s :=
      mkVec (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K) : Fin 1 × Fin 1 → K)
        (Pi.single ((0 : Fin 1), k) (1 : K) : Fin 1 × Fin 2 → K)
        (Pi.single (k, (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K)
    let u_ij (i : Fin a) (j : Fin m) : ∀ s : Fin 3, polyObj.V s :=
      mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
        (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K))
    let srcVec (i : Fin a) (j : Fin m) (k : Fin 2) : ∀ s : Fin 3, srcObj.V s :=
      fun s => u_ij i j s ⊗ₜ[K] mm2Vec k s
    have hsrc_eq : srcObj.t =
        ∑ i : Fin a, ∑ j : Fin m, ∑ k : Fin 2,
          tprod K (s := srcObj.V) (srcVec i j k) :=
      kron_t_eq_double_sum polyObj mm2Obj Finset.univ Finset.univ Finset.univ u_ij mm2Vec rfl rfl
    rw [hsrc_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two, map_add]
    have hH0 : ∀ (u : Fin a → K),
        h0 (u ⊗ₜ[K] (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K) : Fin 1 × Fin 1 → K)) = u := by
      intro u; simp [h0]
    have hH1_0 : ∀ (u : Fin m → K),
        H1 (u ⊗ₜ[K] (Pi.single ((0 : Fin 1), (0 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K)) =
          (q1a_0 u, q1b_0 u) := by
      intro u
      simp only [H1, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have h00 : (Pi.single ((0 : Fin 1), (0 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K) (0, 0) = 1 :=
        Pi.single_eq_same _ _
      have h01 : (Pi.single ((0 : Fin 1), (0 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K) (0, 1) = 0 := by
        simp
      rw [h00, h01, one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero]
    have hH1_1 : ∀ (u : Fin m → K),
        H1 (u ⊗ₜ[K] (Pi.single ((0 : Fin 1), (1 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K)) =
          (q1a_1 u, q1b_1 u) := by
      intro u
      simp only [H1, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have h00 : (Pi.single ((0 : Fin 1), (1 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K) (0, 0) = 0 := by
        simp
      have h01 : (Pi.single ((0 : Fin 1), (1 : Fin 2)) (1 : K) : Fin 1 × Fin 2 → K) (0, 1) = 1 :=
        Pi.single_eq_same _ _
      rw [h00, h01, zero_smul, one_smul, zero_add, zero_smul, one_smul, zero_add]
    have hH2_0 : ∀ (u : Fin (a + m) → K),
        h2 (u ⊗ₜ[K] (Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K)) =
          (p2a_0 u, p2b_0 u) := by
      intro u
      simp only [h2, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have h00 : (Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K) (0, 0) = 1 :=
        Pi.single_eq_same _ _
      have h10 : (Pi.single ((0 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K) (1, 0) = 0 := by
        simp
      rw [h00, h10, one_smul, one_smul, zero_smul, add_zero]
    have hH2_1 : ∀ (u : Fin (a + m) → K),
        h2 (u ⊗ₜ[K] (Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K)) =
          ((0 : V2a), p2b_1 u) := by
      intro u
      simp only [h2, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have h00 : (Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K) (0, 0) = 0 := by
        simp
      have h10 : (Pi.single ((1 : Fin 2), (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K) (1, 0) = 1 :=
        Pi.single_eq_same _ _
      rw [h00, h10, zero_smul, zero_smul, one_smul, zero_add]
    have hterm0 : PiTensorProduct.map H (tprod K (s := srcObj.V) (srcVec i j 0)) =
        tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1a_0 (Pi.single j (1 : K)), q1b_0 (Pi.single j (1 : K)))
          (p2a_0 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K)),
           p2b_0 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K)))) := by
      rw [map_tprod_kron3 polyObj.t mm2Obj.t h0 H1 h2, hH0, hH1_0, hH2_0]
    have hterm1 : PiTensorProduct.map H (tprod K (s := srcObj.V) (srcVec i j 1)) =
        tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1a_1 (Pi.single j (1 : K)), q1b_1 (Pi.single j (1 : K)))
          ((0 : V2a), p2b_1 (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K)))) := by
      rw [map_tprod_kron3 polyObj.t mm2Obj.t h0 H1 h2, hH0, hH1_1, hH2_1]
    rw [hterm0, hterm1]
  -- Helper lemmas evaluating `q1a_0`, `q1a_1`, `q1b_0`, `q1b_1`, `p2a_0`, `p2b_0`, `p2b_1` on `Pi.single`:
  have hq1a0 : ∀ j : Fin m, q1a_0 (Pi.single j (1 : K)) =
      if h : j.1 < m - r then Pi.single (⟨j.1, h⟩ : Fin (m - r)) (1 : K) else 0 := by
    intro j; by_cases h : j.1 < m - r
    · rw [dif_pos h]; ext x
      simp only [q1a_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    · rw [dif_neg h]; ext x
      simp only [q1a_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
      have hne : x.1 ≠ j.1 := by omega
      simp [hne]
  have hq1a1 : ∀ j : Fin m, q1a_1 (Pi.single j (1 : K)) =
      if h : r ≤ j.1 then Pi.single (⟨j.1 - r, by omega⟩ : Fin (m - r)) (1 : K) else 0 := by
    intro j; by_cases h : r ≤ j.1
    · rw [dif_pos h]; ext x
      simp only [q1a_1, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
      have : x.1 + r = j.1 ↔ x.1 = j.1 - r := by omega
      simp [this]
    · rw [dif_neg h]; ext x
      simp only [q1a_1, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
      have hne : x.1 + r ≠ j.1 := by omega
      simp [hne]
  have hq1b0 : ∀ j : Fin m, q1b_0 (Pi.single j (1 : K)) =
      if h : m - r ≤ j.1 then Pi.single (⟨j.1 + r, by omega⟩ : Fin (m + r)) (1 : K) else 0 := by
    intro j; by_cases h : m - r ≤ j.1
    · rw [dif_pos h]; ext k
      simp only [q1b_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
      by_cases hk : m ≤ k.1
      · simp only [dif_pos hk]
        have : k.1 - r = j.1 ↔ k.1 = j.1 + r := by omega
        simp [this]
      · simp only [dif_neg hk]
        have : k.1 ≠ j.1 + r := by omega
        simp [this]
    · rw [dif_neg h]; ext k
      simp only [q1b_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
      by_cases hk : m ≤ k.1
      · simp only [dif_pos hk]
        have : k.1 - r ≠ j.1 := by omega
        simp [this]
      · simp only [dif_neg hk]
  have hq1b1 : ∀ j : Fin m, q1b_1 (Pi.single j (1 : K)) =
      -(Pi.single (⟨j.1, by omega⟩ : Fin (m + r)) (1 : K)) := by
    intro j; ext k
    simp only [q1b_1, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.single_apply, Fin.ext_iff]
    by_cases hk : k.1 < m
    · simp only [dif_pos hk]
    · simp only [dif_neg hk]
      have : k.1 ≠ j.1 := by omega
      simp [this]
  have hp2a0 : ∀ ℓ : Fin (a + m), p2a_0 (Pi.single ℓ (1 : K)) =
      if h : ℓ.1 < a + (m - r) then Pi.single (⟨ℓ.1, h⟩ : Fin (a + (m - r))) (1 : K) else 0 := by
    intro ℓ; by_cases h : ℓ.1 < a + (m - r)
    · rw [dif_pos h]; ext x
      simp only [p2a_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    · rw [dif_neg h]; ext x
      simp only [p2a_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
      have : x.1 ≠ ℓ.1 := by omega
      simp [this]
  have hp2b0 : ∀ ℓ : Fin (a + m), p2b_0 (Pi.single ℓ (1 : K)) =
      Pi.single (⟨ℓ.1 + r, by omega⟩ : Fin (a + (m + r))) (1 : K) := by
    intro ℓ; ext k
    simp only [p2b_0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    by_cases hk : r ≤ k.1
    · simp only [dif_pos hk]
      have : k.1 - r = ℓ.1 ↔ k.1 = ℓ.1 + r := by omega
      simp [this]
    · simp only [dif_neg hk]
      have : k.1 ≠ ℓ.1 + r := by omega
      simp [this]
  have hp2b1 : ∀ ℓ : Fin (a + m), p2b_1 (Pi.single ℓ (1 : K)) =
      -(Pi.single (⟨ℓ.1, by omega⟩ : Fin (a + (m + r))) (1 : K)) := by
    intro ℓ; ext k
    simp only [p2b_1, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.single_apply, Fin.ext_iff]
    by_cases hk : k.1 < a + m
    · simp only [dif_pos hk]
    · simp only [dif_neg hk]
      have : k.1 ≠ ℓ.1 := by omega
      simp [this]
  -- Verify `hvanish` (`ab` block = 0)!
  have hvanish : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2b s)) t = 0 := by
    rw [hsrc_exp, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    simp_rw [map_add, map_tprod_mkVec]
    simp only [LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [Finset.sum_add_distrib]
    have hS0 : (∑ j : Fin m, tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1a_0 (Pi.single j 1)) (p2b_0 (Pi.single ⟨i.1 + j.1, by omega⟩ 1)))) =
        ∑ j : Fin (m - r), tprod K (mkVec (Pi.single i (1 : K) : V0)
          (Pi.single j (1 : K) : V1a) (Pi.single (⟨i.1 + j.1 + r, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b)) := by
      have h1 : ∀ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (q1a_0 (Pi.single j 1))
            (p2b_0 (Pi.single ⟨i.1 + j.1, by omega⟩ 1))) =
          if h : j.1 < m - r then
            tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single ⟨j.1, h⟩ (1 : K) : V1a)
              (Pi.single (⟨i.1 + j.1 + r, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b))
          else 0 := by
        intro j
        rw [hq1a0, hp2b0]
        split_ifs with h
        · rfl
        · exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
      simp_rw [h1]
      by_cases hmr0 : m - r = 0
      · have hL0 : ∀ j : Fin m, ¬ j.1 < m - r := fun j => by omega
        have : IsEmpty (Fin (m - r)) := ⟨fun j => by have := j.2; omega⟩
        simp [hL0]
      rw [sum_dite_zero]
      refine Finset.sum_nbij (fun j : Fin m => if h : j.1 < m - r then ⟨j.1, h⟩ else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
        exact Fin.ext hEq
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], by simp [j.2]⟩
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
    have hS1 : (∑ j : Fin m, tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1a_1 (Pi.single j 1)) (p2b_1 (Pi.single ⟨i.1 + j.1, by omega⟩ 1)))) =
        -(∑ j : Fin (m - r), tprod K (mkVec (Pi.single i (1 : K) : V0)
          (Pi.single j (1 : K) : V1a) (Pi.single (⟨i.1 + j.1 + r, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b))) := by
      have h1 : ∀ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (q1a_1 (Pi.single j 1))
            (p2b_1 (Pi.single ⟨i.1 + j.1, by omega⟩ 1))) =
          if h : r ≤ j.1 then
            -(tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single (⟨j.1 - r, by omega⟩ : Fin (m - r)) (1 : K) : V1a)
              (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b)))
          else 0 := by
        intro j
        rw [hq1a1, hp2b1]
        split_ifs with h
        · exact tprod_mkVec_neg2 _ _ _
        · exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
      simp_rw [h1]
      by_cases hmr0 : m - r = 0
      · have hzero : ∀ j : Fin m, ¬ r ≤ j.1 := fun j => by omega
        have : IsEmpty (Fin (m - r)) := ⟨fun j => by have := j.2; omega⟩
        simp [hzero]
      rw [sum_dite_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun j : Fin m => if h : r ≤ j.1 then ⟨j.1 - r, by omega⟩ else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
        exact Fin.ext (by omega)
      · intro j _
        exact ⟨⟨j.1 + r, by omega⟩, by simp, by simp⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [dif_pos hj, neg_inj]
        congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ =>
          have : i.1 + j.1 = i.1 + (j.1 - r) + r := by omega
          simp [mkVec, this]
    rw [hS0, hS1, add_neg_cancel]
  -- Identify `taa = (polyMulObj K a (m - r)).t` and `tbb = (polyMulObj K a (m + r)).t`!
  have htaa : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.fst K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2a s)) t = (polyMulObj K a (m - r)).t := by
    rw [hsrc_exp, map_sum]
    dsimp only [polyMulObj, mkObj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    simp_rw [map_add, map_tprod_mkVec]
    simp only [LinearMap.id_apply, LinearMap.fst_apply]
    have hterm : ∀ j : Fin m,
        tprod K (mkVec (Pi.single i (1 : K) : V0) (q1a_0 (Pi.single j 1)) (p2a_0 (Pi.single ⟨i.1 + j.1, by omega⟩ 1))) +
        tprod K (mkVec (Pi.single i (1 : K) : V0) (q1a_1 (Pi.single j 1)) (0 : V2a)) =
        if h : j.1 < m - r then
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single (⟨j.1, h⟩ : Fin (m - r)) (1 : K) : V1a)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (m - r))) (1 : K) : V2a))
        else 0 := by
      intro j
      have hz2 : tprod K (mkVec (Pi.single i (1 : K) : V0) (q1a_1 (Pi.single j 1)) (0 : V2a)) = 0 :=
        MultilinearMap.map_coord_zero (tprod K) (2 : Fin 3) rfl
      rw [hz2, add_zero, hq1a0, hp2a0]
      split_ifs with h1 h2
      · rfl
      · exfalso; dsimp only at h2; omega
      · exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
      · exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
    simp_rw [hterm]
    by_cases hmr0 : m - r = 0
    · have hL0 : ∀ j : Fin m, ¬ j.1 < m - r := fun j => by omega
      have : IsEmpty (Fin (m - r)) := ⟨fun j => by have := j.2; omega⟩
      simp [hL0]
    rw [sum_dite_zero]
    refine Finset.sum_nbij (fun j : Fin m => if h : j.1 < m - r then ⟨j.1, h⟩ else ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
      exact Fin.ext hEq
    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], by simp [j.2]⟩
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [hj]
  have htbb : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.snd K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1b V2b s)) t = (polyMulObj K a (m + r)).t := by
    rw [hsrc_exp, map_sum]
    dsimp only [polyMulObj, mkObj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    simp_rw [map_add, map_tprod_mkVec]
    simp only [LinearMap.id_apply, LinearMap.snd_apply]
    rw [Finset.sum_add_distrib]
    -- Split `Fin (m + r)` into `k < m` (from term 1) and `m ≤ k < m + r` (from term 0)!
    have hT0 : (∑ j : Fin m, tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1b_0 (Pi.single j 1)) (p2b_0 (Pi.single ⟨i.1 + j.1, by omega⟩ 1)))) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + r) => m ≤ k.1),
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single k (1 : K) : V1b)
            (Pi.single (⟨i.1 + k.1, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b)) := by
      have h1 : ∀ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (q1b_0 (Pi.single j 1))
            (p2b_0 (Pi.single ⟨i.1 + j.1, by omega⟩ 1))) =
          if h : m - r ≤ j.1 then
            tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single (⟨j.1 + r, by omega⟩ : Fin (m + r)) (1 : K) : V1b)
              (Pi.single (⟨i.1 + j.1 + r, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b))
          else 0 := by
        intro j; rw [hq1b0, hp2b0]; split_ifs with h
        · rfl
        · exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
      simp_rw [h1]
      rw [sum_dite_zero]
      refine Finset.sum_nbij (fun j : Fin m => ⟨j.1 + r, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · intro j₁ _ j₂ _ hEq; simp only [Fin.mk.injEq] at hEq; exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨k.1 - r, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · exact Fin.ext (by dsimp; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [dif_pos hj]
        congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => simp [mkVec, Nat.add_assoc]
    have hT1 : (∑ j : Fin m, tprod K (mkVec (Pi.single i (1 : K) : V0)
          (q1b_1 (Pi.single j 1)) (p2b_1 (Pi.single ⟨i.1 + j.1, by omega⟩ 1)))) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + r) => ¬ m ≤ k.1),
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single k (1 : K) : V1b)
            (Pi.single (⟨i.1 + k.1, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b)) := by
      have h1 : ∀ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (q1b_1 (Pi.single j 1))
            (p2b_1 (Pi.single ⟨i.1 + j.1, by omega⟩ 1))) =
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single (⟨j.1, by omega⟩ : Fin (m + r)) (1 : K) : V1b)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (m + r))) (1 : K) : V2b)) := by
        intro j
        rw [hq1b1, hp2b1]
        exact tprod_mkVec_neg1_neg2 _ _ _
      simp_rw [h1]
      refine Finset.sum_nbij (fun j : Fin m => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact j.2
      · intro j₁ _ j₂ _ hEq; simp only [Fin.mk.injEq] at hEq; exact Fin.ext hEq
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
        exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    rw [hT0, hT1]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m + r) => m ≤ k.1) _
  have hfilt0 := filtration_split_bound φ hθ₃ t (polyMulObj K a (m - r)).t (polyMulObj K a (m + r)).t hvanish htaa htbb
  have hobj1 : mkObj K V0 V1a V2a (polyMulObj K a (m - r)).t = polyMulObj K a (m - r) := by
    unfold polyMulObj; rfl
  have hobj2 : mkObj K V0 V1b V2b (polyMulObj K a (m + r)).t = polyMulObj K a (m + r) := by
    unfold polyMulObj; rfl
  have hfilt' : (φ (TensorQ.toQ (polyMulObj K a (m - r)))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
      (φ (TensorQ.toQ (polyMulObj K a (m + r)))) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
      (φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t))) ^ (((mmTensorData K).θ₃ φ)⁻¹) := by
    rwa [hobj1, hobj2] at hfilt0
  -- Finally bound `φ(srcObj)^(1/θ₃) ≤ 2 * φ(polyMulObj K a m)^(1/θ₃)`!
  have hsrc_eval : (φ (TensorQ.toQ srcObj)) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
      2 * (φ (TensorQ.toQ (polyMulObj K a m))) ^ (((mmTensorData K).θ₃ φ)⁻¹) := by
    have hpoly_eq : polyObj = polyMulObj K a m := by unfold polyMulObj; rfl
    have hmm2_le : TensorObj.Restrict mm2Obj (MMObj K 1 1 2) := by
      let fwd : ∀ s : Fin 3, MMSpace K 1 1 2 s →ₗ[K] mm2Obj.V s := fun s =>
        match s with | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.id | ⟨2, _⟩ => LinearMap.id
      refine ⟨fwd, ?_⟩
      show PiTensorProduct.map fwd (MMTensor K 1 1 2) = mm2Obj.t
      rw [MMTensor, Fin.sum_univ_one, Fin.sum_univ_one, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change PiTensorProduct.map fwd (tprod K (s := MMSpace K 1 1 2) (fun s => match s with
        | ⟨0, _⟩ => (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K) : Fin 1 × Fin 1 → K)
        | ⟨1, _⟩ => (Pi.single ((0 : Fin 1), k) (1 : K) : Fin 1 × Fin 2 → K)
        | ⟨2, _⟩ => (Pi.single (k, (0 : Fin 1)) (1 : K) : Fin 2 × Fin 1 → K))) = _
      rw [PiTensorProduct.map_tprod]
      congr 1; funext s; match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    have hmul : φ (TensorQ.toQ srcObj) ≤
        φ (TensorQ.toQ (polyMulObj K a m)) * (2 : ℝ) ^ ((mmTensorData K).θ₃ φ) := by
      have hprod : φ (TensorQ.toQ srcObj) = φ (TensorQ.toQ polyObj) * φ (TensorQ.toQ mm2Obj) := by
        change φ (TensorQ.toQ polyObj * TensorQ.toQ mm2Obj) = _
        rw [map_mul]
      have h2 : φ (TensorQ.toQ mm2Obj) ≤ (2 : ℝ) ^ ((mmTensorData K).θ₃ φ) := by
        have hle : φ (TensorQ.toQ mm2Obj) ≤ φ (TensorQ.toQ (MMObj K 1 1 2)) :=
          φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hmm2_le)
        have heq : φ (TensorQ.toQ (MMObj K 1 1 2)) = (2 : ℝ) ^ ((mmTensorData K).θ₃ φ) := by
          change φ ((mmTensorData K).MMel 1 1 2) = _
          simpa using (mmTensorData K).MM_eval φ (n := 1) (m := 1) (p := 2) (le_refl 1) (le_refl 1) (by norm_num)
        exact hle.trans_eq heq
      rw [hprod, hpoly_eq]
      exact mul_le_mul_of_nonneg_left h2 (phi_nonneg φ _)
    have hpow := Real.rpow_le_rpow (phi_nonneg φ _) hmul (le_of_lt (inv_pos.mpr hθ₃))
    rw [Real.mul_rpow (phi_nonneg φ _) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ (ne_of_gt hθ₃), Real.rpow_one,
      mul_comm] at hpow
    exact hpow
  have hle_src := Real.rpow_le_rpow (phi_nonneg φ _) ht_le (le_of_lt (inv_pos.mpr hθ₃))
  linarith

private lemma polyF_midpoint_concave {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₃ : 0 < (mmTensorData K).θ₃ φ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    polyF φ t₁ + polyF φ t₂ ≤ 2 * polyF φ ((t₁ + t₂) / 2) := by
  -- WLOG `t₁ ≤ t₂`
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · have h := this ht₂ ht₁ (le_of_not_ge hle)
    rw [add_comm t₂ t₁, add_comm (polyF φ t₂) (polyF φ t₁)] at h
    exact h
  set d := (mmTensorData K).θ₃ φ
  set mid := (t₁ + t₂) / 2
  set rad := (t₂ - t₁) / 2
  have hmid_pos : 0 < mid := by simp only [mid]; linarith
  -- For large `N`: take `a = N`, `m = ⌊N * mid⌋ + 1`, `r = ⌊N * rad⌋` (note `r ≤ m`!).
  -- Then `m - r ≥ ⌊N * t₁⌋`, `m + r ≥ ⌊N * t₂⌋`, and `m ≤ ⌊N * (mid + 2/N)⌋`!
  -- Actually simpler: for any `ε > 0`, show `polyF φ (t₁ - ε) + polyF φ (t₂ - ε) ≤ 2 * polyF φ (mid + ε)`
  -- and let `ε ↓ 0` by continuity!
  have hlim : ∀ ε : ℝ, 0 < ε → ε < t₁ →
      polyF φ (t₁ - ε) + polyF φ (t₂ - ε) ≤ 2 * polyF φ (mid + ε) := by
    intro ε hε hε1
    have ht1' : 0 < t₁ - ε := by linarith
    have ht2' : 0 < t₂ - ε := by linarith
    have hmid' : 0 < mid + ε := by linarith
    have hL1 : Tendsto (fun N : ℕ =>
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊)) / (N : ℝ)) ^ d⁻¹)
        atTop (𝓝 (polyF φ (t₁ - ε))) := by
      have ht := polyProfileVal_tendsto φ zero_lt_one ht1'
      have h1 : (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * (t₁ - ε)⌋₊)) / (N : ℝ)) =
          (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊)) / (N : ℝ)) := by
        ext N; simp [Nat.floor_natCast]
      rw [h1] at ht
      exact (ContinuousAt.rpow_const (continuousAt_id)
        (Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one ht1')))).tendsto.comp ht
    have hL2 : Tendsto (fun N : ℕ =>
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊)) / (N : ℝ)) ^ d⁻¹)
        atTop (𝓝 (polyF φ (t₂ - ε))) := by
      have ht := polyProfileVal_tendsto φ zero_lt_one ht2'
      have h1 : (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * (t₂ - ε)⌋₊)) / (N : ℝ)) =
          (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊)) / (N : ℝ)) := by
        ext N; simp [Nat.floor_natCast]
      rw [h1] at ht
      exact (ContinuousAt.rpow_const (continuousAt_id)
        (Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one ht2')))).tendsto.comp ht
    have hR : Tendsto (fun N : ℕ =>
        2 * (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (mid + ε)⌋₊)) / (N : ℝ)) ^ d⁻¹)
        atTop (𝓝 (2 * polyF φ (mid + ε))) := by
      have ht := polyProfileVal_tendsto φ zero_lt_one hmid'
      have h1 : (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * (mid + ε)⌋₊)) / (N : ℝ)) =
          (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (mid + ε)⌋₊)) / (N : ℝ)) := by
        ext N; simp [Nat.floor_natCast]
      rw [h1] at ht
      exact ((ContinuousAt.rpow_const (continuousAt_id)
        (Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one hmid')))).tendsto.comp ht).const_mul 2
    refine le_of_tendsto_of_tendsto (hL1.add hL2) hR ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNbig : 4 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    have hεN : 4 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNbig
    set m := ⌊(N : ℝ) * (mid + ε)⌋₊
    set r := ⌊(N : ℝ) * rad⌋₊
    have hrm : r ≤ m := Nat.floor_mono (by simp only [mid, rad]; nlinarith)
    have hm_sub : ⌊(N : ℝ) * (t₁ - ε)⌋₊ ≤ m - r := by
      have h1 : ((⌊(N : ℝ) * (t₁ - ε)⌋₊ : ℝ) + (r : ℝ)) ≤ (N : ℝ) * (mid + ε) - 1 := by
        have ha : (⌊(N : ℝ) * (t₁ - ε)⌋₊ : ℝ) ≤ (N : ℝ) * (t₁ - ε) := Nat.floor_le (by positivity)
        have hb : (r : ℝ) ≤ (N : ℝ) * rad := Nat.floor_le (by simp only [rad]; nlinarith)
        simp only [mid, rad] at *
        linarith
      have h2 : (N : ℝ) * (mid + ε) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) * (mid + ε)); linarith
      have hnat : ⌊(N : ℝ) * (t₁ - ε)⌋₊ + r ≤ m := by
        have : ((⌊(N : ℝ) * (t₁ - ε)⌋₊ + r : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
      omega
    have hm_add : ⌊(N : ℝ) * (t₂ - ε)⌋₊ ≤ m + r := by
      have h1 : (⌊(N : ℝ) * (t₂ - ε)⌋₊ : ℝ) ≤ (N : ℝ) * (t₂ - ε) := Nat.floor_le (by positivity)
      have h2 : (N : ℝ) * (mid + ε) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) * (mid + ε)); linarith
      have h3 : (N : ℝ) * rad - 1 < (r : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) * rad); linarith
      have hnat : ⌊(N : ℝ) * (t₂ - ε)⌋₊ ≤ m + r := by
        have : (⌊(N : ℝ) * (t₂ - ε)⌋₊ : ℝ) < ((m + r : ℕ) : ℝ) := by
          push_cast; simp only [mid, rad] at *; linarith
        exact le_of_lt (by exact_mod_cast this)
      exact hnat
    have hmb := polyMulObj_midpoint_bound φ hθ₃ (a := N) hrm
    have hm1 : φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊)) ≤
        φ (TensorQ.toQ (polyMulObj K N (m - r))) :=
      φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_mono (le_refl N) hm_sub))
    have hm2 : φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊)) ≤
        φ (TensorQ.toQ (polyMulObj K N (m + r))) :=
      φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_mono (le_refl N) hm_add))
    have hstep : (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊))) ^ d⁻¹ +
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊))) ^ d⁻¹ ≤
        2 * (φ (TensorQ.toQ (polyMulObj K N m))) ^ d⁻¹ := by
      have r1 := Real.rpow_le_rpow (phi_nonneg φ _) hm1 (le_of_lt (inv_pos.mpr hθ₃))
      have r2 := Real.rpow_le_rpow (phi_nonneg φ _) hm2 (le_of_lt (inv_pos.mpr hθ₃))
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt (Real.rpow_pos_of_pos hNpos d⁻¹))
    simp only [Real.div_rpow (phi_nonneg φ _) (le_of_lt hNpos)]
    have hlhs : ((φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊))) ^ d⁻¹ +
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊))) ^ d⁻¹) / (N : ℝ) ^ d⁻¹ =
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₁ - ε)⌋₊))) ^ d⁻¹ / (N : ℝ) ^ d⁻¹ +
        (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (t₂ - ε)⌋₊))) ^ d⁻¹ / (N : ℝ) ^ d⁻¹ :=
      add_div _ _ _
    have hrhs : (2 * (φ (TensorQ.toQ (polyMulObj K N m))) ^ d⁻¹) / (N : ℝ) ^ d⁻¹ =
        2 * ((φ (TensorQ.toQ (polyMulObj K N m))) ^ d⁻¹ / (N : ℝ) ^ d⁻¹) := mul_div_assoc _ _ _
    linarith
  -- Send `ε ↓ 0` using continuity of `polyF φ`!
  have hcont := continuousOn_polyF φ
  have hid0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hc1 : Tendsto (fun ε : ℝ => polyF φ (t₁ - ε)) (𝓝[>] 0) (𝓝 (polyF φ t₁)) :=
    (hcont.continuousAt (Ioi_mem_nhds ht₁)).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := t₁)).sub hid0)
  have hc2 : Tendsto (fun ε : ℝ => polyF φ (t₂ - ε)) (𝓝[>] 0) (𝓝 (polyF φ t₂)) :=
    (hcont.continuousAt (Ioi_mem_nhds ht₂)).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := t₂)).sub hid0)
  have hcm : Tendsto (fun ε : ℝ => 2 * polyF φ (mid + ε)) (𝓝[>] 0) (𝓝 (2 * polyF φ mid)) :=
    ((hcont.continuousAt (Ioi_mem_nhds hmid_pos)).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := mid)).add hid0)).const_mul 2
  refine le_of_tendsto_of_tendsto (hc1.add hc2) hcm ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht₁)] with ε hε hε1
  exact hlim ε hε hε1

/-! ## Step 6: Three-block cut `2 * polyF φ t + polyF φ' t ≤ polyF φ (3 * t + 1)` -/

/-- `permObj (Equiv.swap 1 2) (MMObj K 1 1 q)` is isomorphic to `MMObj K 1 1 q`,
so `θ₃ (permPoint φ (Equiv.swap 1 2)) = θ₃ φ`. -/
private lemma θ₃_permPoint_swap12 {K : Type u} [Field K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K)) :
    (mmTensorData K).θ₃ (permPoint φ (Equiv.swap (1 : Fin 3) 2)) = (mmTensorData K).θ₃ φ := by
  have hiso : TensorObj.Isomorphic
      (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (MMObj K 1 1 2)) (MMObj K 1 1 2) := by
    let e1 : MMSpace K 1 1 2 1 ≃ₗ[K] MMSpace K 1 1 2 2 :=
      { toFun := fun g p => g (p.2, p.1), invFun := fun g p => g (p.2, p.1)
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let bwd : ∀ s : Fin 3, MMSpace K 1 1 2 s →ₗ[K] MMSpace K 1 1 2 ((Equiv.swap (1 : Fin 3) 2).symm s) :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => e1.toLinearMap
        | ⟨2, _⟩ => e1.symm.toLinearMap
    let fwd : ∀ s : Fin 3, MMSpace K 1 1 2 ((Equiv.swap (1 : Fin 3) 2).symm s) →ₗ[K] MMSpace K 1 1 2 s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => e1.symm.toLinearMap
        | ⟨2, _⟩ => e1.toLinearMap
    have hbwd_t : PiTensorProduct.map bwd (MMTensor K 1 1 2) =
        PiTensorProduct.reindex K (MMSpace K 1 1 2) (Equiv.swap (1 : Fin 3) 2) (MMTensor K 1 1 2) := by
      rw [MMTensor, map_sum, map_sum]
      simp_rw [map_sum, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1; funext s; match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        change e1 (Pi.single ((0 : Fin 1), k) (1 : K)) = Pi.single (k, (0 : Fin 1)) (1 : K)
        funext ⟨a, b⟩; simp [e1, Pi.single_apply, Prod.mk.injEq, and_comm]
      | ⟨2, _⟩ =>
        change e1.symm (Pi.single (k, (0 : Fin 1)) (1 : K)) = Pi.single ((0 : Fin 1), k) (1 : K)
        funext ⟨a, b⟩; simp [e1, Pi.single_apply, Prod.mk.injEq, and_comm]
    have hcomp : (fun s => fwd s ∘ₗ bwd s) = fun _ => LinearMap.id := by
      funext s; match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact LinearMap.ext fun _ => rfl
      | ⟨2, _⟩ => exact LinearMap.ext fun _ => rfl
    refine ⟨⟨bwd, hbwd_t⟩, ⟨fwd, ?_⟩⟩
    show PiTensorProduct.map fwd
        (PiTensorProduct.reindex K (MMSpace K 1 1 2) (Equiv.swap (1 : Fin 3) 2) (MMTensor K 1 1 2)) =
      MMTensor K 1 1 2
    rw [← hbwd_t, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hcomp,
      PiTensorProduct.map_id, LinearMap.id_apply]
  unfold MMData.θ₃
  congr 1
  change Real.log (φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (MMObj K 1 1 2)))) =
    Real.log (φ (TensorQ.toQ (MMObj K 1 1 2)))
  have hq : TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (MMObj K 1 1 2)) =
      TensorQ.toQ (MMObj K 1 1 2) := Quotient.sound hiso
  rw [hq]

/-- Discrete 3-block cut on `polyMulObj K a (3 * m + a)`:
`2 * φ(M(a, m))^(1/θ₃) + φ(swap₁₂ M(a, m))^(1/θ₃) ≤ φ(M(a, 3*m + a))^(1/θ₃)`. -/
private lemma polyMulObj_three_block_bound {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₃ : 0 < (mmTensorData K).θ₃ φ) (a m : ℕ) :
    2 * (φ (TensorQ.toQ (polyMulObj K a m))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
    (φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a m)))) ^
      (((mmTensorData K).θ₃ φ)⁻¹) ≤
    (φ (TensorQ.toQ (polyMulObj K a (3 * m + a)))) ^ (((mmTensorData K).θ₃ φ)⁻¹) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0_base : (polyMulObj K a 0).t = 0 := by
      dsimp only [polyMulObj, mkObj]
      simp only [Fin.sum_univ_zero, Finset.sum_const_zero]; rfl
    have hzero1 : φ (TensorQ.toQ (polyMulObj K a 0)) = 0 := by
      have hle : TensorObj.Restrict (polyMulObj K a 0) TensorObj.zeroObj :=
        ⟨fun _ => 0, by rw [h0_base]; exact map_zero _⟩
      have h1 : φ (TensorQ.toQ (polyMulObj K a 0)) ≤ φ (TensorQ.toQ TensorObj.zeroObj) :=
        φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hle)
      have h2 : φ (TensorQ.toQ TensorObj.zeroObj) = 0 := map_zero φ
      linarith [phi_nonneg φ (TensorQ.toQ (polyMulObj K a 0))]
    have hzero2 : φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a 0))) = 0 := by
      have h0 : (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a 0)).t = 0 := by
        show (PiTensorProduct.reindex K _ (Equiv.swap (1 : Fin 3) 2)) (polyMulObj K a 0).t = 0
        rw [h0_base, map_zero]
      have hle : TensorObj.Restrict (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a 0)) TensorObj.zeroObj :=
        ⟨fun _ => 0, by rw [h0]; exact map_zero _⟩
      have h1 : φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a 0))) ≤
          φ (TensorQ.toQ TensorObj.zeroObj) := φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hle)
      have h2 : φ (TensorQ.toQ TensorObj.zeroObj) = 0 := map_zero φ
      linarith [phi_nonneg φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a 0)))]
    rw [hzero1, hzero2, Real.zero_rpow (ne_of_gt (inv_pos.mpr hθ₃)), mul_zero, add_zero]
    exact Real.rpow_nonneg (phi_nonneg φ _) _
  let V0 := Fin a → K
  let V1a := (Fin m → K) × (Fin m → K)
  let V1b := Fin (a + m) → K
  let V2a := (Fin (a + m) → K) × (Fin (a + m) → K)
  let V2b := Fin m → K
  -- Split `Fin (3*m + a)` into Block 0 `[0, m)`, Block 1 `[m, 2*m + a)` (reversed!), Block 2 `[2*m + a, 3*m + a)`!
  let split1 : (Fin (3 * m + a) → K) →ₗ[K] (V1a × V1b) :=
    { toFun := fun g =>
        ((fun j => g ⟨j.1, by omega⟩, fun j => g ⟨2 * m + a + j.1, by omega⟩),
         fun s => g ⟨m + (a + m - 1 - s.1), by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Split `Fin (a + (3*m + a))` into Block 0 `[0, a+m)`, Block 1 `[a+m, a+2*m)` (reversed!), Block 2 `[a+2*m, 2*a+3*m)`!
  let split2 : (Fin (a + (3 * m + a)) → K) →ₗ[K] (V2a × V2b) :=
    { toFun := fun h =>
        ((fun ℓ => h ⟨ℓ.1, by omega⟩, fun ℓ => h ⟨a + 2 * m + ℓ.1, by omega⟩),
         fun k => h ⟨a + m + (m - 1 - k.1), by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Vsrc := mkSpaces V0 (Fin (3 * m + a) → K) (Fin (a + (3 * m + a)) → K)
  let tsrc : PiTensorProduct K Vsrc := (polyMulObj K a (3 * m + a)).t
  let Vm := mkSpaces V0 (Fin m → K) (Fin (a + m) → K)
  let tm : PiTensorProduct K Vm := (polyMulObj K a m).t
  let H : ∀ s : Fin 3, Vsrc s →ₗ[K] mkSpaces V0 (V1a × V1b) (V2a × V2b) s :=
    fun s => match s with | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => split1 | ⟨2, _⟩ => split2
  obtain ⟨t, ht_def⟩ : ∃ t : PiTensorProduct K (mkSpaces V0 (V1a × V1b) (V2a × V2b)),
      t = PiTensorProduct.map H tsrc := ⟨_, rfl⟩
  have ht_le : φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t)) ≤
      φ (TensorQ.toQ (polyMulObj K a (3 * m + a))) := by
    rw [ht_def]; exact φ.monotone' ((tensorPreorder_le_toQ _ _).mpr ⟨H, rfl⟩)
  -- Check `ab` block vanishes: if `j < m` then `i + j < a + m`, and if `2*m + a ≤ j` then `i + j ≥ a + 2*m`!
  have hvanish : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2b s)) t = 0 := by
    rw [ht_def, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    change PiTensorProduct.map _
        (∑ i : Fin a, ∑ j : Fin (3 * m + a),
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single j (1 : K) : Fin (3 * m + a) → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K) : Fin (a + (3 * m + a)) → K))) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [PiTensorProduct.map_tprod]
    by_cases hj : j.1 < m ∨ 2 * m + a ≤ j.1
    · -- Mode 2's `snd` (`split2`'s Block 1, indices `[a + m, a + 2*m)`) vanishes!
      have h2 : (LinearMap.snd K V2a V2b ∘ₗ split2)
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K)) = 0 := by
        ext k
        simp only [LinearMap.comp_apply, LinearMap.snd_apply, split2, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
        have hne : a + m + (m - 1 - k.1) ≠ i.1 + j.1 := by rcases hj with h | h <;> omega
        simp [hne]
        rfl
      exact MultilinearMap.map_coord_zero (tprod K) (2 : Fin 3) h2
    · -- Mode 1's `fst` (`split1`'s Blocks 0 & 2) vanishes!
      have h1 : (LinearMap.fst K V1a V1b ∘ₗ split1) (Pi.single j (1 : K)) = 0 := by
        ext x
        · simp only [LinearMap.comp_apply, LinearMap.fst_apply, split1, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Prod.fst_zero, Pi.zero_apply]
          have hne : x.1 ≠ j.1 := by omega
          simp [hne]
        · simp only [LinearMap.comp_apply, LinearMap.fst_apply, split1, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Prod.snd_zero, Pi.zero_apply]
          have hne : 2 * m + a + x.1 ≠ j.1 := by omega
          simp [hne]
      exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1
  -- Identify `taa = (shared0Add tm tm).t`!
  have htaa : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.fst K V1a V1b
      | ⟨2, _⟩ => LinearMap.fst K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2a s)) t =
      (shared0Add tm tm).t := by
    rw [ht_def, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    let inc1 : ∀ s : Fin 3, Vm s →ₗ[K] mkSpaces V0 V1a V2a s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.inl K _ _ | ⟨2, _⟩ => LinearMap.inl K _ _
    let inc2 : ∀ s : Fin 3, Vm s →ₗ[K] mkSpaces V0 V1a V2a s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.inr K _ _ | ⟨2, _⟩ => LinearMap.inr K _ _
    change PiTensorProduct.map _
        (∑ i : Fin a, ∑ j : Fin (3 * m + a),
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single j (1 : K) : Fin (3 * m + a) → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K) : Fin (a + (3 * m + a)) → K))) =
      PiTensorProduct.map inc1
        (∑ i : Fin a, ∑ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single j (1 : K) : Fin m → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K) : Fin (a + m) → K))) +
      PiTensorProduct.map inc2
        (∑ i : Fin a, ∑ j : Fin m,
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single j (1 : K) : Fin m → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K) : Fin (a + m) → K)))
    simp only [map_sum, PiTensorProduct.map_tprod]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit_j : ∀ j : Fin (3 * m + a),
        tprod K (fun s => ((match s with
            | ⟨0, _⟩ => LinearMap.id
            | ⟨1, _⟩ => LinearMap.fst K V1a V1b
            | ⟨2, _⟩ => LinearMap.fst K V2a V2b :
            mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1a V2a s) ∘ₗ H s)
          (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K)) s)) =
        (if h0 : j.1 < m then
          tprod K (mkVec (Pi.single i (1 : K))
            ((Pi.single (⟨j.1, h0⟩ : Fin m) (1 : K), (0 : Fin m → K)))
            ((Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + m)) (1 : K), (0 : Fin (a + m) → K))))
        else 0) +
        (if h2 : 2 * m + a ≤ j.1 then
          tprod K (mkVec (Pi.single i (1 : K))
            (((0 : Fin m → K), Pi.single (⟨j.1 - (2 * m + a), by omega⟩ : Fin m) (1 : K)))
            (((0 : Fin (a + m) → K), Pi.single (⟨i.1 + (j.1 - (2 * m + a)), by omega⟩ : Fin (a + m)) (1 : K))))
        else 0) := by
      intro j
      by_cases h0 : j.1 < m
      · rw [dif_pos h0, dif_neg (by omega : ¬ 2 * m + a ≤ j.1), add_zero]
        congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          ext x
          · simp [H, split1, mkVec, Pi.single_apply, Fin.ext_iff]
          · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split1, LinearMap.coe_mk,
              AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
            have : 2 * m + a + x.1 ≠ j.1 := by omega
            simp [this]
        | ⟨2, _⟩ =>
          ext x
          · simp [H, split2, mkVec, Pi.single_apply, Fin.ext_iff]
          · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split2, LinearMap.coe_mk,
              AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
            have : a + 2 * m + x.1 ≠ i.1 + j.1 := by omega
            simp [this]
      · by_cases h2 : 2 * m + a ≤ j.1
        · rw [dif_neg h0, dif_pos h2, zero_add]
          congr 1; funext s; match s with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ =>
            ext x
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split1, LinearMap.coe_mk,
                AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
              have : x.1 ≠ j.1 := by omega
              simp [this]
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split1, LinearMap.coe_mk,
                AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff]
              have : 2 * m + a + x.1 = j.1 ↔ x.1 = j.1 - (2 * m + a) := by omega
              simp [this]
          | ⟨2, _⟩ =>
            ext x
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split2, LinearMap.coe_mk,
                AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
              have : x.1 ≠ i.1 + j.1 := by omega
              simp [this]
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, H, split2, LinearMap.coe_mk,
                AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff]
              have : a + 2 * m + x.1 = i.1 + j.1 ↔ x.1 = i.1 + (j.1 - (2 * m + a)) := by omega
              simp [this]
        · rw [dif_neg h0, dif_neg h2, add_zero]
          have h1 : (LinearMap.fst K V1a V1b ∘ₗ split1) (Pi.single j (1 : K)) = 0 := by
            ext x
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, split1, LinearMap.coe_mk,
                AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Prod.fst_zero, Pi.zero_apply]
              have : x.1 ≠ j.1 := by omega
              simp [this]
            · simp only [LinearMap.comp_apply, LinearMap.fst_apply, split1, LinearMap.coe_mk,
                AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Prod.snd_zero, Pi.zero_apply]
              have : 2 * m + a + x.1 ≠ j.1 := by omega
              simp [this]
          exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1
    simp_rw [hsplit_j]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [sum_dite_zero]
      refine Finset.sum_nbij (fun j : Fin (3 * m + a) => if h : j.1 < m then ⟨j.1, h⟩ else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq; exact Fin.ext hEq
      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.2], by simp [j.2]⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [dif_pos hj]; congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    · rw [sum_dite_zero]
      refine Finset.sum_nbij (fun j : Fin (3 * m + a) =>
        if h : 2 * m + a ≤ j.1 then ⟨j.1 - (2 * m + a), by omega⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq; exact Fin.ext (by omega)
      · intro j _; exact ⟨⟨2 * m + a + j.1, by omega⟩, by simp, by simp⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [dif_pos hj]; congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  -- Identify `tbb` with `TensorObj.permObj (Equiv.swap 1 2) (polyMulObj K a m)`!
  have htbb : PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.snd K V1a V1b
      | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
      mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1b V2b s)) t =
      PiTensorProduct.map (fun s : Fin 3 => (match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.id
        | ⟨2, _⟩ => LinearMap.id :
        Vm ((Equiv.swap (1 : Fin 3) 2).symm s) →ₗ[K] mkSpaces V0 V1b V2b s))
        (PiTensorProduct.reindex K Vm (Equiv.swap (1 : Fin 3) 2) tm) := by
    rw [ht_def, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    change PiTensorProduct.map _
        (∑ i : Fin a, ∑ j : Fin (3 * m + a),
          tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single j (1 : K) : Fin (3 * m + a) → K)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K) : Fin (a + (3 * m + a)) → K))) =
      PiTensorProduct.map _
        ((PiTensorProduct.reindex K Vm (Equiv.swap (1 : Fin 3) 2))
          (∑ i : Fin a, ∑ k : Fin m,
            tprod K (mkVec (Pi.single i (1 : K) : V0) (Pi.single k (1 : K) : Fin m → K)
              (Pi.single (⟨i.1 + k.1, by omega⟩ : Fin (a + m)) (1 : K) : Fin (a + m) → K))))
    simp only [map_sum, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∀ j : Fin (3 * m + a),
        tprod K (fun s => ((match s with
            | ⟨0, _⟩ => LinearMap.id
            | ⟨1, _⟩ => LinearMap.snd K V1a V1b
            | ⟨2, _⟩ => LinearMap.snd K V2a V2b :
            mkSpaces V0 (V1a × V1b) (V2a × V2b) s →ₗ[K] mkSpaces V0 V1b V2b s) ∘ₗ H s)
          (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K)) s)) =
        if h : a + m ≤ i.1 + j.1 ∧ i.1 + j.1 < a + 2 * m then
          tprod K (fun s : Fin 3 =>
            (match s with
              | ⟨0, _⟩ => LinearMap.id
              | ⟨1, _⟩ => LinearMap.id
              | ⟨2, _⟩ => LinearMap.id :
              Vm ((Equiv.swap (1 : Fin 3) 2).symm s) →ₗ[K] mkSpaces V0 V1b V2b s)
              (mkVec (Pi.single i (1 : K))
                (Pi.single (⟨a + 2 * m - 1 - (i.1 + j.1), by omega⟩ : Fin m) (1 : K))
                (Pi.single (⟨i.1 + (a + 2 * m - 1 - (i.1 + j.1)), by omega⟩ : Fin (a + m)) (1 : K))
                ((Equiv.swap (1 : Fin 3) 2).symm s)))
        else 0 := by
      intro j
      by_cases h : a + m ≤ i.1 + j.1 ∧ i.1 + j.1 < a + 2 * m
      · rw [dif_pos h]
        congr 1; funext s; match s with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ =>
          ext x
          simp only [LinearMap.comp_apply, LinearMap.snd_apply, H, split1,
            LinearMap.coe_mk, AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff]
          change (if m + (a + m - 1 - x.1) = j.1 then (1 : K) else 0) =
            (Pi.single (⟨i.1 + (a + 2 * m - 1 - (i.1 + j.1)), by omega⟩ : Fin (a + m)) (1 : K) : Fin (a + m) → K) x
          simp only [Pi.single_apply, Fin.ext_iff]
          have : m + (a + m - 1 - x.1) = j.1 ↔ x.1 = i.1 + (a + 2 * m - 1 - (i.1 + j.1)) := by omega
          simp [this]
        | ⟨2, _⟩ =>
          ext x
          simp only [LinearMap.comp_apply, LinearMap.snd_apply, H, split2,
            LinearMap.coe_mk, AddHom.coe_mk, mkVec, Pi.single_apply, Fin.ext_iff]
          change (if a + m + (m - 1 - x.1) = i.1 + j.1 then (1 : K) else 0) =
            (Pi.single (⟨a + 2 * m - 1 - (i.1 + j.1), by omega⟩ : Fin m) (1 : K) : Fin m → K) x
          simp only [Pi.single_apply, Fin.ext_iff]
          have : a + m + (m - 1 - x.1) = i.1 + j.1 ↔ x.1 = a + 2 * m - 1 - (i.1 + j.1) := by omega
          simp [this]
      · rw [dif_neg h]
        have h2 : (LinearMap.snd K V2a V2b ∘ₗ split2)
            (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (a + (3 * m + a))) (1 : K)) = 0 := by
          ext k
          simp only [LinearMap.comp_apply, LinearMap.snd_apply, split2, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
          have : a + m + (m - 1 - k.1) ≠ i.1 + j.1 := by omega
          simp [this]
          rfl
        exact MultilinearMap.map_coord_zero (tprod K) (2 : Fin 3) h2
    simp_rw [hterm]
    rw [sum_dite_zero]
    refine Finset.sum_nbij
      (fun j : Fin (3 * m + a) =>
        if h : a + m ≤ i.1 + j.1 ∧ i.1 + j.1 < a + 2 * m then
          ⟨a + 2 * m - 1 - (i.1 + j.1), by omega⟩
        else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [dif_pos hj₁, dif_pos hj₂, Fin.mk.injEq] at hEq
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨a + 2 * m - 1 - k.1 - i.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hcond : a + m ≤ i.1 + (a + 2 * m - 1 - k.1 - i.1) ∧
            i.1 + (a + 2 * m - 1 - k.1 - i.1) < a + 2 * m := by omega
        simp only [dif_pos hcond]; exact Fin.ext (by dsimp; omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [dif_pos hj]
  let tbb_rhs : PiTensorProduct K (mkSpaces V0 V1b V2b) :=
    PiTensorProduct.map (fun s : Fin 3 => (match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.id
      | ⟨2, _⟩ => LinearMap.id :
      Vm ((Equiv.swap (1 : Fin 3) 2).symm s) →ₗ[K] mkSpaces V0 V1b V2b s))
      (PiTensorProduct.reindex K Vm (Equiv.swap (1 : Fin 3) 2) tm)
  have hfilt : (φ (TensorQ.toQ (shared0Add tm tm))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
      (φ (TensorQ.toQ (mkObj K V0 V1b V2b tbb_rhs))) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
      (φ (TensorQ.toQ (mkObj K V0 (V1a × V1b) (V2a × V2b) t))) ^ (((mmTensorData K).θ₃ φ)⁻¹) :=
    filtration_split_bound φ hθ₃ t (shared0Add tm tm).t tbb_rhs hvanish htaa htbb
  -- Relate `mkObj ... tbb_rhs` to `TensorObj.permObj (Equiv.swap 1 2) (polyMulObj K a m)`!
  have hperm_le : TensorObj.Restrict
      (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a m))
      (mkObj K V0 V1b V2b tbb_rhs) := by
    let back : ∀ s : Fin 3, mkSpaces V0 V1b V2b s →ₗ[K] Vm ((Equiv.swap (1 : Fin 3) 2).symm s) :=
      fun s => match s with | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.id | ⟨2, _⟩ => LinearMap.id
    refine ⟨back, ?_⟩
    show PiTensorProduct.map back tbb_rhs = PiTensorProduct.reindex K Vm (Equiv.swap (1 : Fin 3) 2) tm
    dsimp only [tbb_rhs]
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hid : (fun s : Fin 3 => back s ∘ₗ (match s with
        | ⟨0, _⟩ => LinearMap.id | ⟨1, _⟩ => LinearMap.id | ⟨2, _⟩ => LinearMap.id :
        Vm ((Equiv.swap (1 : Fin 3) 2).symm s) →ₗ[K] mkSpaces V0 V1b V2b s)) = fun _ => LinearMap.id := by
      funext s; match s with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [hid, PiTensorProduct.map_id, LinearMap.id_apply]
  have hperm_phi :
      (φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K a m)))) ^
        (((mmTensorData K).θ₃ φ)⁻¹) ≤
      (φ (TensorQ.toQ (mkObj K V0 V1b V2b tbb_rhs))) ^
        (((mmTensorData K).θ₃ φ)⁻¹) :=
    Real.rpow_le_rpow (phi_nonneg φ _) (φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hperm_le))
      (le_of_lt (inv_pos.mpr hθ₃))
  -- Apply `shared_leg_sum_bound` once more to `shared0Add tm tm`!
  have h2 : (φ (TensorQ.toQ (polyMulObj K a m))) ^ (((mmTensorData K).θ₃ φ)⁻¹) +
      (φ (TensorQ.toQ (polyMulObj K a m))) ^ (((mmTensorData K).θ₃ φ)⁻¹) ≤
      (φ (TensorQ.toQ (shared0Add tm tm))) ^ (((mmTensorData K).θ₃ φ)⁻¹) :=
    SimpleOmega94.shared_leg_sum_bound φ hθ₃ tm tm
  have hmono := Real.rpow_le_rpow (phi_nonneg φ _) ht_le (le_of_lt (inv_pos.mpr hθ₃))
  linarith

private lemma polyF_tripling {K : Type u} [Field K] [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (hθ₃ : 0 < (mmTensorData K).θ₃ φ) {t : ℝ} (ht : 0 < t) :
    2 * polyF φ t + polyF (permPoint φ (Equiv.swap 1 2)) t ≤ polyF φ (3 * t + 1) := by
  set φ' := permPoint φ (Equiv.swap (1 : Fin 3) 2)
  have hθ₃' : (mmTensorData K).θ₃ φ' = (mmTensorData K).θ₃ φ := θ₃_permPoint_swap12 φ
  set d := (mmTensorData K).θ₃ φ
  have hL1 : Tendsto (fun N : ℕ =>
      2 * (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) ^ d⁻¹)
      atTop (𝓝 (2 * polyF φ t)) := by
    have ht1 := polyProfileVal_tendsto φ zero_lt_one ht
    have h1 : (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) =
        (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) := by
      ext N; simp [Nat.floor_natCast]
    rw [h1] at ht1
    exact ((ContinuousAt.rpow_const continuousAt_id
      (Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one ht)))).tendsto.comp ht1).const_mul 2
  have hL2 : Tendsto (fun N : ℕ =>
      (φ' (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) ^ d⁻¹)
      atTop (𝓝 (polyF φ' t)) := by
    have ht2 := polyProfileVal_tendsto φ' zero_lt_one ht
    have h1 : (fun N : ℕ => φ' (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) =
        (fun N : ℕ => φ' (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊)) / (N : ℝ)) := by
      ext N; simp [Nat.floor_natCast]
    rw [h1] at ht2
    have hF : polyF φ' t = (polyProfileVal φ' 1 t) ^ d⁻¹ := by unfold polyF; rw [hθ₃']
    rw [hF]
    exact (ContinuousAt.rpow_const continuousAt_id
      (Or.inl (ne_of_gt (polyProfileVal_pos φ' zero_lt_one ht)))).tendsto.comp ht2
  have hR : Tendsto (fun N : ℕ =>
      (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (3 * t + 1)⌋₊)) / (N : ℝ)) ^ d⁻¹)
      atTop (𝓝 (polyF φ (3 * t + 1))) := by
    have ht3 := polyProfileVal_tendsto φ zero_lt_one (by linarith : 0 < 3 * t + 1)
    have h1 : (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K ⌊(N : ℝ) * 1⌋₊ ⌊(N : ℝ) * (3 * t + 1)⌋₊)) / (N : ℝ)) =
        (fun N : ℕ => φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (3 * t + 1)⌋₊)) / (N : ℝ)) := by
      ext N; simp [Nat.floor_natCast]
    rw [h1] at ht3
    exact (ContinuousAt.rpow_const continuousAt_id
      (Or.inl (ne_of_gt (polyProfileVal_pos φ zero_lt_one (by linarith))))).tendsto.comp ht3
  refine le_of_tendsto_of_tendsto (hL1.add hL2) hR ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hle_b : 3 * ⌊(N : ℝ) * t⌋₊ + N ≤ ⌊(N : ℝ) * (3 * t + 1)⌋₊ := by
    refine Nat.le_floor ?_
    have hf : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (by positivity)
    push_cast; linarith
  have h3 := polyMulObj_three_block_bound φ hθ₃ N ⌊(N : ℝ) * t⌋₊
  have hm : φ (TensorQ.toQ (polyMulObj K N (3 * ⌊(N : ℝ) * t⌋₊ + N))) ≤
      φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (3 * t + 1)⌋₊)) :=
    φ.monotone' ((tensorPreorder_le_toQ _ _).mpr (polyMulObj_mono (le_refl N) hle_b))
  have hmr := Real.rpow_le_rpow (phi_nonneg φ _) hm (le_of_lt (inv_pos.mpr hθ₃))
  have hstep : 2 * (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹ +
      (φ' (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹ ≤
      (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * (3 * t + 1)⌋₊))) ^ d⁻¹ := by
    change _ + (φ (TensorQ.toQ (TensorObj.permObj (Equiv.swap (1 : Fin 3) 2) (polyMulObj K N ⌊(N : ℝ) * t⌋₊)))) ^ d⁻¹ ≤ _
    dsimp only [d] at *
    linarith
  have hdiv := div_le_div_of_nonneg_right hstep (le_of_lt (Real.rpow_pos_of_pos hNpos d⁻¹))
  simp only [Real.div_rpow (phi_nonneg φ _) (le_of_lt hNpos),
    Real.div_rpow (phi_nonneg φ' _) (le_of_lt hNpos)]
  have hlhs : (2 * (φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹ +
      (φ' (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹) / (N : ℝ) ^ d⁻¹ =
      2 * ((φ (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹ / (N : ℝ) ^ d⁻¹) +
      (φ' (TensorQ.toQ (polyMulObj K N ⌊(N : ℝ) * t⌋₊))) ^ d⁻¹ / (N : ℝ) ^ d⁻¹ := by ring
  linarith

/-! ## Step 7: Real analysis of positive continuous midpoint-concave functions with tripling -/

/-- A continuous midpoint-concave function on `(0, ∞)` is concave on `(0, ∞)`. -/
private lemma concaveOn_of_continuous_midpoint {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hmid : ∀ x y : ℝ, 0 < x → 0 < y → f x + f y ≤ 2 * f ((x + y) / 2)) :
    ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y) := by
  -- First prove for dyadic rationals `k / 2^n` by induction on `n`.
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n → ∀ {x y : ℝ}, 0 < x → 0 < y →
      let θ : ℝ := (k : ℝ) / (2 ^ n : ℝ)
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y) := by
    intro n
    induction n with
    | zero =>
      intro k hk x y _ _
      dsimp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk x y hx hy
      dsimp only
      have h2n : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have h2n1 : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      by_cases hke : Even k
      · rcases hke with ⟨m, rfl⟩
        have hm : m ≤ 2 ^ n := by omega
        have heq : ((m + m : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (m : ℝ) / (2 ^ n : ℝ) := by
          push_cast [pow_succ]; field_simp [ne_of_gt h2n]; ring
        rw [heq]; exact ih m hm hx hy
      · -- Odd `k = 2*m + 1`: average of `m / 2^n` and `(m + 1) / 2^n`!
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hke
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        set θ₁ : ℝ := (m : ℝ) / (2 ^ n : ℝ)
        set θ₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
        set θ : ℝ := ((2 * m + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ)
        have hθ_mid : θ = (θ₁ + θ₂) / 2 := by
          simp only [θ, θ₁, θ₂]; push_cast [pow_succ]; field_simp [ne_of_gt h2n]; ring
        have hp1 : 0 < (1 - θ₁) * x + θ₁ * y := by
          have h0 : 0 ≤ θ₁ := by positivity
          have h1 : θ₁ ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hm1)
          have hmin : min x y ≤ (1 - θ₁) * x + θ₁ * y := by nlinarith [min_le_left x y, min_le_right x y]
          linarith [lt_min hx hy]
        have hp2 : 0 < (1 - θ₂) * x + θ₂ * y := by
          have h0 : 0 ≤ θ₂ := by positivity
          have h1 : θ₂ ≤ 1 := (div_le_one h2n).mpr (by exact_mod_cast hm2)
          have hmin : min x y ≤ (1 - θ₂) * x + θ₂ * y := by nlinarith [min_le_left x y, min_le_right x y]
          linarith [lt_min hx hy]
        have hmid_pt : (((1 - θ₁) * x + θ₁ * y) + ((1 - θ₂) * x + θ₂ * y)) / 2 =
            (1 - θ) * x + θ * y := by rw [hθ_mid]; ring
        have h1 := ih m hm1 hx hy
        have h2 := ih (m + 1) hm2 hx hy
        dsimp only at h1 h2
        have h3 := hmid _ _ hp1 hp2
        rw [hmid_pt, hθ_mid] at h3
        have hlin : (1 - (θ₁ + θ₂) / 2) * f x + (θ₁ + θ₂) / 2 * f y =
            ((1 - θ₁) * f x + θ₁ * f y + ((1 - θ₂) * f x + θ₂ * f y)) / 2 := by ring
        rw [hθ_mid, hlin]; linarith
  -- Extend from dyadic rationals to all `θ ∈ [0, 1]` by continuity!
  intro x y θ hx hy hθ0 hθ1
  let seq : ℕ → ℝ := fun n => (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) / (2 ^ n : ℝ)
  have hseq_tendsto : Tendsto seq atTop (𝓝 θ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hlo : (2 ^ n : ℝ) * θ - 1 < (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((2 ^ n : ℝ) * θ); linarith
    have hhi : (⌊(2 ^ n : ℝ) * θ⌋₊ : ℝ) ≤ (2 ^ n : ℝ) * θ := Nat.floor_le (by positivity)
    have h1 : seq n ≤ θ := (div_le_iff₀ h2n_pos).mpr (by linarith)
    have h2 : θ - 1 / (2 ^ n : ℝ) < seq n := by
      have : θ - 1 / (2 ^ n : ℝ) = ((2 ^ n : ℝ) * θ - 1) / (2 ^ n : ℝ) := by
        field_simp [ne_of_gt h2n_pos]
      rw [this]
      exact div_lt_div_of_pos_right hlo h2n_pos
    have hpow : (n : ℝ) < (2 ^ n : ℝ) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      exact_mod_cast this
    have hinv : 1 / (2 ^ n : ℝ) < ε := by
      rw [div_lt_iff₀ h2n_pos]
      have h1' : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      have h2' := (div_lt_iff₀ hε).mp h1'
      nlinarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpt_pos : 0 < (1 - θ) * x + θ * y := by
    have hmin : min x y ≤ (1 - θ) * x + θ * y := by nlinarith [min_le_left x y, min_le_right x y]
    linarith [lt_min hx hy]
  have hL : Tendsto (fun n => (1 - seq n) * f x + seq n * f y) atTop
      (𝓝 ((1 - θ) * f x + θ * f y)) :=
    ((tendsto_const_nhds.sub hseq_tendsto).mul_const _).add (hseq_tendsto.mul_const _)
  have hR : Tendsto (fun n => f ((1 - seq n) * x + seq n * y)) atTop
      (𝓝 (f ((1 - θ) * x + θ * y))) :=
    (hcont.continuousAt (Ioi_mem_nhds hpt_pos)).tendsto.comp
      (((tendsto_const_nhds.sub hseq_tendsto).mul_const x).add (hseq_tendsto.mul_const y))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards with n
  have hle_k : ⌊(2 ^ n : ℝ) * θ⌋₊ ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    have : (2 ^ n : ℝ) * θ ≤ (2 ^ n : ℝ) * 1 := mul_le_mul_of_nonneg_left hθ1 (by positivity)
    simpa using this
  exact hdyadic n ⌊(2 ^ n : ℝ) * θ⌋₊ hle_k hx hy

/-- Purely 1D real analysis for a symmetric pair `(f, g)` of positive continuous concave functions
on `(0, ∞)` obeying the 3-block tripling inequalities `2 f(t) + g(t) ≤ f(3t + 1)` and
`2 g(t) + f(t) ≤ g(3t + 1)`. -/
private lemma concave_tripling_analysis {f g : ℝ → ℝ}
    (hf_pos : ∀ t > 0, 0 < f t) (hg_pos : ∀ t > 0, 0 < g t)
    (hf_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * f x + θ * f y ≤ f ((1 - θ) * x + θ * y))
    (hg_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * g x + θ * g y ≤ g ((1 - θ) * x + θ * y))
    (hf_trip : ∀ t > 0, 2 * f t + g t ≤ f (3 * t + 1))
    (hg_trip : ∀ t > 0, 2 * g t + f t ≤ g (3 * t + 1)) :
    let σf := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t / t }
    let σg := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t / t }
    let βf := sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } / σf
    let βg := sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t } / σg
    0 < σf ∧ σg = σf ∧ 0 ≤ βf ∧ βf + βg ≤ 1 ∧
      (∀ t > 0, f t ≤ σf * (t + βf)) ∧
      (∀ t > 0, ∀ h > 0, h * t * σf ≤ f ((1 + h) * t) - f t) := by
  intro σf σg βf βg
  -- Helper: for any positive concave `h` on `(0, ∞)`, `t ↦ h(t)/t` is antitone and tends to `sInf`.
  have hslope_props : ∀ (h : ℝ → ℝ),
      (∀ t > 0, 0 < h t) →
      (∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
        (1 - θ) * h x + θ * h y ≤ h ((1 - θ) * x + θ * y)) →
      let σ := sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t }
      (∀ t > 0, σ ≤ h t / t) ∧
      Tendsto (fun t => h t / t) atTop (𝓝 σ) ∧
      (∀ s t : ℝ, 0 < s → s < t → σ * (t - s) ≤ h t - h s) := by
    intro h hh_pos hh_conc σ
    have hbdd : BddBelow { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t } :=
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (div_pos (hh_pos t ht) ht)⟩
    have hle_all : ∀ t > 0, σ ≤ h t / t := fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩
    -- Secant monotonicity: for `0 < x < y < z`, `(h y - h x)/(y - x) ≥ (h z - h y)/(z - y)`!
    have hsec_anti : ∀ {x y z : ℝ}, 0 < x → x < y → y < z →
        (h z - h y) / (z - y) ≤ (h y - h x) / (y - x) := by
      intro x y z hx hxy hyz
      set θ := (y - x) / (z - x)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hy_eq : (1 - θ) * x + θ * z = y := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < z - x)]; ring
      have hc := @hh_conc x z θ hx (by linarith) hθ0 hθ1
      rw [hy_eq] at hc
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul : (z - x) * ((1 - θ) * h x + θ * h z) ≤ (z - x) * h y :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have hexp : (z - x) * ((1 - θ) * h x + θ * h z) = (z - y) * h x + (y - x) * h z := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < z - x)]; ring
      linarith
    -- Antitonicity of `t ↦ h(t)/t`: for `0 < s < t`, `h(t)/t ≤ h(s)/s`!
    have hdiv_anti : ∀ {s t : ℝ}, 0 < s → s < t → h t / t ≤ h s / s := by
      intro s t hs hst
      -- For any `0 < ε < s`, `(1 - θ) * h ε + θ * h t ≤ h s` where `θ = (s - ε)/(t - ε)`!
      -- Since `h ε > 0`, `θ * h t ≤ h s`; letting `ε ↓ 0` gives `(s/t) * h t ≤ h s`!
      by_contra hlt
      push Not at hlt
      have hgap : 0 < s * h t - t * h s := by
        rw [div_lt_div_iff₀ hs (by linarith)] at hlt; linarith
      set ε := min (s / 2) ((s * h t - t * h s) / (2 * h t))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hgap (by linarith [hh_pos t (by linarith)]))
      have hεs : ε < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      set θ := (s - ε) / (t - ε)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hs_eq : (1 - θ) * ε + θ * t = s := by
        simp only [θ]; field_simp [ne_of_gt (by linarith : 0 < t - ε)]; ring
      have hc := @hh_conc ε t θ hε_pos (by linarith) hθ0 hθ1
      rw [hs_eq] at hc
      have hpos_first : 0 ≤ (1 - θ) * h ε := mul_nonneg (by linarith) (le_of_lt (hh_pos ε hε_pos))
      have hθht : θ * h t ≤ h s := by linarith
      have hmul : (s - ε) * h t ≤ (t - ε) * h s := by
        have hθht' : (s - ε) * h t / (t - ε) ≤ h s := by
          simpa only [θ, div_mul_eq_mul_div] using hθht
        have hle := (div_le_iff₀ (by linarith : 0 < t - ε)).mp hθht'
        linarith
      have hε_le : ε * h t ≤ (s * h t - t * h s) / 2 := by
        have h1 : ε ≤ (s * h t - t * h s) / (2 * h t) := min_le_right _ _
        have h2 := (le_div_iff₀ (show 0 < 2 * h t by linarith [hh_pos t (by linarith)])).mp h1
        linarith
      have hεhs : 0 < ε * h s := mul_pos hε_pos (hh_pos s hs)
      linarith
    have htend : Tendsto (fun t => h t / t) atTop (𝓝 σ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = h t / t }.Nonempty := ⟨h 1 / 1, 1, zero_lt_one, rfl⟩
      obtain ⟨r₀, ⟨t₀, ht₀, rfl⟩, hr₀⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right σ hε)
      refine ⟨t₀ + 1, fun t ht => ?_⟩
      have ht_pos : 0 < t := by linarith
      have h1 : σ ≤ h t / t := hle_all t ht_pos
      have h2 : h t / t ≤ h t₀ / t₀ := hdiv_anti ht₀ (by linarith)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsec_ge : ∀ s t : ℝ, 0 < s → s < t → σ * (t - s) ≤ h t - h s := by
      intro s t hs hst
      rw [← le_div_iff₀ (by linarith : 0 < t - s)]
      -- For `z > t`, `(h z - h t)/(z - t) ≤ (h t - h s)/(t - s)`, and LHS `→ σ` as `z → ∞`!
      have hlim_z : Tendsto (fun z : ℝ => (h z - h t) / (z - t)) atTop (𝓝 σ) := by
        have h1 : Tendsto (fun z : ℝ => (h z / z - h t / z) / (1 - t / z)) atTop (𝓝 ((σ - 0) / (1 - 0))) := by
          refine (htend.sub (tendsto_const_nhds.div_atTop tendsto_id)).div
            (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num)
        simp only [sub_zero, div_one] at h1
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (max t 1)] with z hz
        have hz_pos : 0 < z := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right t 1) hz)
        have hzt : t < z := lt_of_le_of_lt (le_max_left t 1) hz
        field_simp [ne_of_gt hz_pos, ne_of_gt (by linarith : 0 < z - t)]
      refine le_of_tendsto hlim_z ?_
      filter_upwards [Filter.eventually_gt_atTop t] with z hz
      exact hsec_anti hs hst hz
    exact ⟨hle_all, htend, hsec_ge⟩
  obtain ⟨hf_le, hf_lim, hf_sec⟩ := hslope_props f hf_pos hf_conc
  obtain ⟨hg_le, hg_lim, hg_sec⟩ := hslope_props g hg_pos hg_conc
  -- Equal asymptotic slopes `σg = σf` from `2 f(t) + g(t) ≤ f(3t + 1)` and symmetric!
  have hσ_le : ∀ (h₁ h₂ : ℝ → ℝ) (σ₁ σ₂ : ℝ),
      Tendsto (fun t => h₁ t / t) atTop (𝓝 σ₁) →
      Tendsto (fun t => h₂ t / t) atTop (𝓝 σ₂) →
      (∀ t > 0, 2 * h₁ t + h₂ t ≤ h₁ (3 * t + 1)) → σ₂ ≤ σ₁ := by
    intro h₁ h₂ σ₁ σ₂ hl₁ hl₂ htr
    have hL : Tendsto (fun t => (2 * h₁ t + h₂ t) / (3 * t + 1)) atTop
        (𝓝 ((2 * σ₁ + σ₂) / 3)) := by
      have h1 : Tendsto (fun t => (2 * (h₁ t / t) + h₂ t / t) / (3 + 1 / t)) atTop
          (𝓝 ((2 * σ₁ + σ₂) / (3 + 0))) :=
        (((hl₁.const_mul 2).add hl₂).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by norm_num))
      simp only [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      field_simp [ne_of_gt ht, ne_of_gt (by linarith : 0 < 3 * t + 1)]
    have hR : Tendsto (fun t => h₁ (3 * t + 1) / (3 * t + 1)) atTop (𝓝 σ₁) :=
      hl₁.comp ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds)
    have hle : (2 * σ₁ + σ₂) / 3 ≤ σ₁ := by
      refine le_of_tendsto_of_tendsto hL hR ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_le_div_of_nonneg_right (htr t ht) (by linarith)
    linarith
  have hσ_eq : σg = σf :=
    le_antisymm (hσ_le f g σf σg hf_lim hg_lim hf_trip) (hσ_le g f σg σf hg_lim hf_lim hg_trip)
  -- Iterate `G(t) / (t + 1/2) ≤ G(3t + 1) / ((3t + 1) + 1/2)` along `t_k = (t + 1/2)*3^k - 1/2`!
  have hG_bound : ∀ t > 0, (f t + g t) / (t + 1 / 2) ≤ 2 * σf := by
    intro t ht
    let seq : ℕ → ℝ := fun k => (t + 1 / 2) * (3 : ℝ) ^ k - 1 / 2
    have hseq_pos : ∀ k, 0 < seq k := by
      intro k
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      simp only [seq]; nlinarith
    have hseq_step : ∀ k, seq (k + 1) = 3 * seq k + 1 := by
      intro k; simp only [seq, pow_succ]; ring
    have hmono_k : ∀ k, (f t + g t) / (t + 1 / 2) ≤ (f (seq k) + g (seq k)) / (seq k + 1 / 2) := by
      intro k
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        have hstep := add_le_add (hf_trip (seq k) (hseq_pos k)) (hg_trip (seq k) (hseq_pos k))
        have h3 : 3 * (f (seq k) + g (seq k)) ≤ f (seq (k + 1)) + g (seq (k + 1)) := by
          rw [hseq_step k]; linarith
        have hden : seq (k + 1) + 1 / 2 = 3 * (seq k + 1 / 2) := by rw [hseq_step k]; ring
        have hstep_div : (f (seq k) + g (seq k)) / (seq k + 1 / 2) ≤
            (f (seq (k + 1)) + g (seq (k + 1))) / (seq (k + 1) + 1 / 2) := by
          rw [hden, div_le_div_iff₀ (by linarith [hseq_pos k]) (by linarith [hseq_pos k])]
          nlinarith [hseq_pos k]
        exact ih.trans hstep_div
    have hseq_atTop : Tendsto seq atTop atTop := by
      have hpow : Tendsto (fun k : ℕ => (3 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (hpow.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds
    have hG_lim : Tendsto (fun s => (f s + g s) / (s + 1 / 2)) atTop (𝓝 (2 * σf)) := by
      have h1 : Tendsto (fun s => (f s / s + g s / s) / (1 + 1 / (2 * s))) atTop
          (𝓝 ((σf + σg) / (1 + 0))) := by
        refine (hf_lim.add hg_lim).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))) (by norm_num)
      rw [hσ_eq, add_zero, div_one, ← two_mul] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      field_simp [ne_of_gt hs, ne_of_gt (by linarith : 0 < s + 1 / 2)]
    exact ge_of_tendsto (hG_lim.comp hseq_atTop) (Filter.Eventually.of_forall hmono_k)
  have hσ_pos : 0 < σf := by
    have h1 := hG_bound 1 zero_lt_one
    have hf1 := hf_pos 1 zero_lt_one
    have hg1 := hg_pos 1 zero_lt_one
    have hpos : 0 < (f 1 + g 1) / (1 + 1 / 2) := div_pos (by linarith) (by norm_num)
    linarith
  -- Intercept bounds from `f t - σf * t + (g t - σf * t) ≤ σf` and monotonicity of `t ↦ f t - σf * t`!
  have hdiff_sum : ∀ t > 0, (f t - σf * t) + (g t - σf * t) ≤ σf := by
    intro t ht
    have h := hG_bound t ht
    rw [div_le_iff₀ (by linarith : 0 < t + 1 / 2)] at h
    linarith
  have hdiff_f_nn : ∀ t > 0, 0 ≤ f t - σf * t := fun t ht => by
    have := (le_div_iff₀ ht).mp (hf_le t ht); linarith
  have hdiff_g_nn : ∀ t > 0, 0 ≤ g t - σg * t := fun t ht => by
    have := (le_div_iff₀ ht).mp (hg_le t ht); linarith
  have hdiff_f_mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → f s - σf * s ≤ f t - σf * t := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_refl _
    · have := hf_sec s t hs hlt; linarith
  have hdiff_g_mono : ∀ {s t : ℝ}, 0 < s → s ≤ t → g s - σg * s ≤ g t - σg * t := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_refl _
    · have := hg_sec s t hs hlt; linarith
  have hSf_bdd : BddAbove { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } := by
    refine ⟨σf, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hdiff_sum t ht
    have h2 := hdiff_g_nn t ht
    rw [hσ_eq] at h2
    linarith
  have hSg_bdd : BddAbove { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t } := by
    refine ⟨σf, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hdiff_sum t ht
    have h2 := hdiff_f_nn t ht
    rw [hσ_eq]; linarith
  have hSf_ne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t }.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hSg_ne : { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σg * t }.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hβf_nn : 0 ≤ βf :=
    div_nonneg (le_trans (hdiff_f_nn 1 zero_lt_one) (le_csSup hSf_bdd ⟨1, zero_lt_one, rfl⟩))
      (le_of_lt hσ_pos)
  have hβ_sum : βf + βg ≤ 1 := by
    simp only [βf, βg, hσ_eq, ← add_div]
    rw [div_le_one hσ_pos]
    have h1 : ∀ a ∈ { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t },
        ∀ b ∈ { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t }, a + b ≤ σf := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      set T := max t₁ t₂
      have hT : 0 < T := lt_of_lt_of_le ht₁ (le_max_left _ _)
      have m1 := hdiff_f_mono ht₁ (le_max_left t₁ t₂)
      have m2 : g t₂ - σf * t₂ ≤ g T - σf * T := by
        simpa [hσ_eq] using hdiff_g_mono ht₂ (le_max_right t₁ t₂)
      have hs := hdiff_sum T hT
      linarith
    have hsup1 : sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } ≤
        σf - sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t } := by
      refine csSup_le hSf_ne fun a ha => ?_
      have hsub : sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = g t - σf * t } ≤ σf - a := by
        refine csSup_le (by simpa [hσ_eq] using hSg_ne) fun b hb => ?_
        linarith [h1 a ha b hb]
      linarith
    linarith
  have hupper : ∀ t > 0, f t ≤ σf * (t + βf) := by
    intro t ht
    have hle : f t - σf * t ≤ sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } :=
      le_csSup hSf_bdd ⟨t, ht, rfl⟩
    have hmul : σf * βf = sSup { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = f t - σf * t } :=
      mul_div_cancel₀ _ (ne_of_gt hσ_pos)
    linarith
  have hsec_low : ∀ t > 0, ∀ h > 0, h * t * σf ≤ f ((1 + h) * t) - f t := by
    intro t ht h hh
    have hstep := hf_sec t ((1 + h) * t) ht (by nlinarith)
    have heq : (1 + h) * t - t = h * t := by ring
    rw [heq] at hstep
    linarith
  exact ⟨hσ_pos, hσ_eq, hβf_nn, hβ_sum, hupper, hsec_low⟩

end SimpleOmega94.PolyProfile

open SimpleOmega94.PolyProfile in
theorem solution {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ) :
    (∀ x y : ℝ, 0 < x → 0 < y → 0 < polyProfileVal φ x y) ∧
    (∀ c x y : ℝ, 0 < c → 0 < x → 0 < y →
      polyProfileVal φ (c * x) (c * y) = c * polyProfileVal φ x y) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      polyProfileVal (permPoint φ (Equiv.swap 1 0)) x y = polyProfileVal φ y x) ∧
    ContinuousOn (polyF φ) (Set.Ioi 0) ∧
    0 < polySlope φ ∧
    polySlope (permPoint φ (Equiv.swap 1 2)) = polySlope φ ∧
    0 ≤ polyIntercept φ ∧
    polyIntercept φ + polyIntercept (permPoint φ (Equiv.swap 1 2)) ≤ 1 ∧
    (∀ t : ℝ, 0 < t → polyF φ t ≤ polySlope φ * (t + polyIntercept φ)) ∧
    (∀ t h : ℝ, 0 < t → 0 < h →
      h * t * polySlope φ ≤ polyF φ ((1 + h) * t) - polyF φ t) := by
  set φ' := permPoint φ (Equiv.swap (1 : Fin 3) 2)
  have hθ₃' : 0 < (MME.mmTensorData K).θ₃ φ' := by
    rw [θ₃_permPoint_swap12 φ]; exact hθ₃
  have hinv : permPoint φ' (Equiv.swap (1 : Fin 3) 2) = φ := by
    have hperm_comp : ∀ (σ τ : Equiv.Perm (Fin 3)),
        permPoint (permPoint φ σ) τ = permPoint φ (σ * τ) := by
      intro σ τ
      ext x
      induction x using Quotient.inductionOn with | _ X =>
      change φ (MME.TensorQ.toQ (MME.TensorObj.permObj σ (MME.TensorObj.permObj τ X))) =
        φ (MME.TensorQ.toQ (MME.TensorObj.permObj (σ * τ) X))
      congr 1; apply Quotient.sound
      have ht : (MME.TensorObj.permObj σ (MME.TensorObj.permObj τ X)).t =
          (MME.TensorObj.permObj (σ * τ) X).t := by
        show (PiTensorProduct.reindex K (fun i => X.V (τ.symm i)) σ)
            ((PiTensorProduct.reindex K X.V τ) X.t) =
          (PiTensorProduct.reindex K X.V (σ * τ)) X.t
        induction X.t using PiTensorProduct.induction_on with
        | smul_tprod c v =>
          simp only [map_smul, PiTensorProduct.reindex_tprod]
          congr 2
        | add a b iha ihb =>
          rw [map_add, map_add, map_add, iha, ihb]
          rfl
      refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
      · show PiTensorProduct.map (fun _ => LinearMap.id) (MME.TensorObj.permObj (σ * τ) X).t =
          (MME.TensorObj.permObj σ (MME.TensorObj.permObj τ X)).t
        rw [PiTensorProduct.map_id, LinearMap.id_apply, ht]
      · show PiTensorProduct.map (fun _ => LinearMap.id)
            (MME.TensorObj.permObj σ (MME.TensorObj.permObj τ X)).t =
          (MME.TensorObj.permObj (σ * τ) X).t
        rw [PiTensorProduct.map_id, LinearMap.id_apply, ht]
    have hperm_one : permPoint φ (1 : Equiv.Perm (Fin 3)) = φ := by
      ext x
      induction x using Quotient.inductionOn with | _ X =>
      change φ (MME.TensorQ.toQ (MME.TensorObj.permObj 1 X)) = φ (MME.TensorQ.toQ X)
      congr 1; apply Quotient.sound
      have ht : (MME.TensorObj.permObj 1 X).t = X.t := by
        show (PiTensorProduct.reindex K X.V (1 : Equiv.Perm (Fin 3))) X.t = X.t
        induction X.t using PiTensorProduct.induction_on with
        | smul_tprod c v =>
          simp only [map_smul, PiTensorProduct.reindex_tprod]
          rfl
        | add a b iha ihb =>
          rw [map_add, iha, ihb]
          rfl
      refine ⟨⟨fun _ => LinearMap.id, ?_⟩, ⟨fun _ => LinearMap.id, ?_⟩⟩
      · show PiTensorProduct.map (fun _ => LinearMap.id) X.t = (MME.TensorObj.permObj 1 X).t
        rw [PiTensorProduct.map_id, LinearMap.id_apply, ht]
      · show PiTensorProduct.map (fun _ => LinearMap.id) (MME.TensorObj.permObj 1 X).t = X.t
        rw [PiTensorProduct.map_id]
        exact ht
    dsimp only [φ']
    rw [hperm_comp, Equiv.swap_mul_self, hperm_one]
  have hf_pos : ∀ t > 0, 0 < polyF φ t := fun t ht =>
    Real.rpow_pos_of_pos (polyProfileVal_pos φ zero_lt_one ht) _
  have hg_pos : ∀ t > 0, 0 < polyF φ' t := fun t ht =>
    Real.rpow_pos_of_pos (polyProfileVal_pos φ' zero_lt_one ht) _
  have hf_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * polyF φ x + θ * polyF φ y ≤ polyF φ ((1 - θ) * x + θ * y) :=
    concaveOn_of_continuous_midpoint (continuousOn_polyF φ)
      (fun x y hx hy => polyF_midpoint_concave φ hθ₃ hx hy)
  have hg_conc : ∀ {x y θ : ℝ}, 0 < x → 0 < y → 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * polyF φ' x + θ * polyF φ' y ≤ polyF φ' ((1 - θ) * x + θ * y) :=
    concaveOn_of_continuous_midpoint (continuousOn_polyF φ')
      (fun x y hx hy => polyF_midpoint_concave φ' hθ₃' hx hy)
  have hf_trip : ∀ t > 0, 2 * polyF φ t + polyF φ' t ≤ polyF φ (3 * t + 1) :=
    fun t ht => polyF_tripling φ hθ₃ ht
  have hg_trip : ∀ t > 0, 2 * polyF φ' t + polyF φ t ≤ polyF φ' (3 * t + 1) := by
    intro t ht
    have h := polyF_tripling φ' hθ₃' ht
    rwa [hinv] at h
  obtain ⟨hσ_pos, hσ_eq, hβ_nn, hβ_sum, hupper, hsec⟩ :=
    concave_tripling_analysis hf_pos hg_pos hf_conc hg_conc hf_trip hg_trip
  refine ⟨fun x y hx hy => polyProfileVal_pos φ hx hy,
    fun c x y hc hx hy => polyProfileVal_hom φ hc hx hy,
    fun x y _ _ => polyProfileVal_swap10 φ x y,
    continuousOn_polyF φ, hσ_pos, hσ_eq, hβ_nn, hβ_sum, hupper,
    fun t h ht hh => hsec t ht h hh⟩
