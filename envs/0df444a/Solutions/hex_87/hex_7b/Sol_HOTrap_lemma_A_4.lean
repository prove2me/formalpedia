-- Prove2me | solution 1 for HOTrap.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T07:34:57.610925+00:00
-- url     : https://prove2.me/submissions/d596b305-c857-45eb-ba89-0d6c89d6f8db

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_24.hex_b8.Def_HOTrap_CkNear
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_55.hex_4d.Def_HOTrap_polyEval
import Definitions.hex_40.hex_db.Def_HOTrap_PolyLE
import Definitions.hex_aa.hex_be.Def_HOTrap_IsPolyMap
import Definitions.hex_08.hex_74.Def_HOTrap_IsUnisolvent
import Definitions.hex_e9.hex_30.Def_HOTrap_IsLagrangeBasis
import Definitions.hex_a2.hex_07.Def_HOTrap_interpolant
import Definitions.hex_88.hex_9a.Def_HOTrap_taylorPoly
import Theorems.hex_61.hex_f3.Thm_HOTrap_lemma_A_3

universe u

namespace HOTrap.InterpolationStability

open Set Filter Topology

variable {d : ℕ}

/-! ### Polynomial functions -/

/-- Polynomial functions on `ℝ^d` are differentiable. -/
lemma differentiable_polyEval (P : MvPolynomial (Fin d) ℝ) : Differentiable ℝ (polyEval d P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : polyEval d (MvPolynomial.C a) = fun _ => a := by
      funext y
      simp [polyEval]
    rw [h]
    exact differentiable_const a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h : polyEval d (p * MvPolynomial.X i) =
        fun y => polyEval d p y * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
      funext y
      simp [polyEval]
    rw [h]
    exact hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable

/-- The norm of the gradient is the norm of the derivative. -/
lemma norm_gradient_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

/-! ### Reproduction of the polynomial space by interpolation -/

/-- Interpolation reproduces every element of `Q`: `φ = ∑ᵢ φ(zᵢ) ℓᵢ`. -/
lemma reproduce {n : ℕ} {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : φ ∈ Q) (y : EuclideanSpace ℝ (Fin d)) :
    φ y = ∑ i, φ (z i) * ℓ i y := by
  classical
  obtain ⟨hmem, hone, hzero⟩ := hℓ
  have hsum : (∑ i, φ (z i) • ℓ i) ∈ Q :=
    Q.sum_mem fun i _ => Q.smul_mem _ (hmem i)
  have hval : ∀ w, (∑ i, φ (z i) • ℓ i) w = ∑ i, φ (z i) * ℓ i w := by
    intro w
    simp [Finset.sum_apply]
  have heq : (⟨φ, hφ⟩ : Q) = ⟨∑ i, φ (z i) • ℓ i, hsum⟩ := by
    apply huni.1
    funext k
    show φ (z k) = (∑ i, φ (z i) • ℓ i) (z k)
    rw [hval, Finset.sum_eq_single k]
    · rw [hone k, mul_one]
    · intro i _ hik
      rw [hzero i k hik, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have h2 : φ = ∑ i, φ (z i) • ℓ i := congrArg Subtype.val heq
  calc φ y = (∑ i, φ (z i) • ℓ i) y := by rw [← h2]
    _ = ∑ i, φ (z i) * ℓ i y := hval y

/-- Interpolation reproduces every polynomial map with components in `Q`:
`T = ∑ᵢ ℓᵢ T(zᵢ)`. -/
lemma polyMap_reproduce {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {T : EuclideanSpace ℝ (Fin d) → G} (hT : IsPolyMap Q T) (y : EuclideanSpace ℝ (Fin d)) :
    T y = ∑ i, ℓ i y • T (z i) := by
  obtain ⟨m, φ, g, hφ, rfl⟩ := hT
  have h : ∀ k, φ k y • g k = ∑ i, ℓ i y • (φ k (z i) • g k) := by
    intro k
    rw [reproduce huni hℓ (hφ k) y, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_comm]
  show ∑ k, φ k y • g k = ∑ i, ℓ i y • ∑ k, φ k (z i) • g k
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]

/-- The error identity `I = T + ∑ᵢ ℓᵢ eᵢ` with `eᵢ = F̃ᵢ − T(zᵢ)`. -/
lemma interpolant_eq {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    {T : EuclideanSpace ℝ (Fin d) → G} (hT : IsPolyMap Q T) (Ft : Fin n → G)
    (y : EuclideanSpace ℝ (Fin d)) :
    interpolant ℓ Ft y = T y + ∑ i, ℓ i y • (Ft i - T (z i)) := by
  rw [polyMap_reproduce huni hℓ hT y]
  unfold interpolant
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add]
  congr 1
  abel

/-- The nodal errors `eᵢ = F̃ᵢ − T(zᵢ)` are at most `r + τ`. -/
lemma nodal_error {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : Fin n → EuclideanSpace ℝ (Fin d)} {F T : EuclideanSpace ℝ (Fin d) → G} {Ft : Fin n → G}
    {τ r : ℝ} (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (hr : ∀ i, ‖F (z i) - T (z i)‖ ≤ r) (i : Fin n) :
    ‖Ft i - T (z i)‖ ≤ r + τ := by
  calc ‖Ft i - T (z i)‖ = ‖(Ft i - F (z i)) + (F (z i) - T (z i))‖ := by
        congr 1
        abel
    _ ≤ ‖Ft i - F (z i)‖ + ‖F (z i) - T (z i)‖ := norm_add_le _ _
    _ ≤ τ + r := add_le_add (hFt i) (hr i)
    _ = r + τ := add_comm _ _

/-! ### The value and derivative bounds -/

/-- **Value bound (55).** -/
theorem value_bound {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (hn : 1 ≤ n)
    (C : Set (EuclideanSpace ℝ (Fin d))) {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    (F : EuclideanSpace ℝ (Fin d) → G) (Ft : Fin n → G) (τ : ℝ)
    (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (Λ₀ : ℝ) (hΛ₀ : ∀ y ∈ C, ∑ i, |ℓ i y| ≤ Λ₀)
    (T : EuclideanSpace ℝ (Fin d) → G) (hT : IsPolyMap Q T) (r M : ℝ)
    (hr : ∀ i, ‖F (z i) - T (z i)‖ ≤ r) (hM : ∀ y ∈ C, ‖T y - F y‖ ≤ M)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ C) :
    ‖interpolant ℓ Ft y - F y‖ ≤ M + Λ₀ * (r + τ) := by
  have he := nodal_error hFt hr
  have hrτ : 0 ≤ r + τ := (norm_nonneg _).trans (he ⟨0, hn⟩)
  rw [interpolant_eq huni hℓ hT Ft y]
  calc ‖T y + ∑ i, ℓ i y • (Ft i - T (z i)) - F y‖
      = ‖(T y - F y) + ∑ i, ℓ i y • (Ft i - T (z i))‖ := by
        congr 1
        abel
    _ ≤ ‖T y - F y‖ + ‖∑ i, ℓ i y • (Ft i - T (z i))‖ := norm_add_le _ _
    _ ≤ M + ∑ i, |ℓ i y| * (r + τ) := by
        refine add_le_add (hM y hy) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = M + (∑ i, |ℓ i y|) * (r + τ) := by rw [Finset.sum_mul]
    _ ≤ M + Λ₀ * (r + τ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hΛ₀ y hy) hrτ)

/-- **Derivative bound (55).** -/
theorem deriv_bound {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (hn : 1 ≤ n)
    (C : Set (EuclideanSpace ℝ (Fin d))) {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hQ : Q ≤ LinearMap.range (polyEval d))
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    (F : EuclideanSpace ℝ (Fin d) → G) (Ft : Fin n → G) (τ : ℝ)
    (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (Λ₁ : ℝ)
    (hΛ₁ : ∀ y ∈ C, ∑ i, ‖gradient (ℓ i) y‖ ≤ Λ₁)
    (T : EuclideanSpace ℝ (Fin d) → G) (hT : IsPolyMap Q T) (r M : ℝ)
    (hr : ∀ i, ‖F (z i) - T (z i)‖ ≤ r) (hM : ∀ y ∈ C, ‖fderiv ℝ T y - fderiv ℝ F y‖ ≤ M)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ C) :
    ‖fderiv ℝ (interpolant ℓ Ft) y - fderiv ℝ F y‖ ≤ M + Λ₁ * (r + τ) := by
  have he := nodal_error hFt hr
  have hrτ : 0 ≤ r + τ := (norm_nonneg _).trans (he ⟨0, hn⟩)
  have hdiffQ : ∀ φ ∈ Q, Differentiable ℝ φ := by
    intro φ hφ
    obtain ⟨P, rfl⟩ := hQ hφ
    exact differentiable_polyEval P
  have hTdiff : Differentiable ℝ T := by
    obtain ⟨m, φ, g, hφ, rfl⟩ := hT
    exact Differentiable.fun_sum fun k _ => (hdiffQ _ (hφ k)).smul_const (g k)
  have hI : interpolant ℓ Ft = fun w => T w + ∑ i, ℓ i w • (Ft i - T (z i)) :=
    funext (interpolant_eq huni hℓ hT Ft)
  have hsum : HasFDerivAt (fun w => ∑ i, ℓ i w • (Ft i - T (z i)))
      (∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - T (z i))) y :=
    HasFDerivAt.fun_sum fun i _ =>
      ((hdiffQ _ (hℓ.1 i)).differentiableAt.hasFDerivAt).smul_const _
  have hfd : fderiv ℝ (interpolant ℓ Ft) y =
      fderiv ℝ T y + ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - T (z i)) := by
    rw [hI]
    exact ((hTdiff y).hasFDerivAt.add hsum).fderiv
  rw [hfd]
  calc ‖fderiv ℝ T y + ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - T (z i)) - fderiv ℝ F y‖
      = ‖(fderiv ℝ T y - fderiv ℝ F y) +
          ∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - T (z i))‖ := by
        congr 1
        abel
    _ ≤ ‖fderiv ℝ T y - fderiv ℝ F y‖ +
          ‖∑ i, (fderiv ℝ (ℓ i) y).smulRight (Ft i - T (z i))‖ := norm_add_le _ _
    _ ≤ M + ∑ i, ‖gradient (ℓ i) y‖ * (r + τ) := by
        refine add_le_add (hM y hy) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_gradient_eq]
        exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
    _ = M + (∑ i, ‖gradient (ℓ i) y‖) * (r + τ) := by rw [Finset.sum_mul]
    _ ≤ M + Λ₁ * (r + τ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hΛ₁ y hy) hrτ)

/-! ### The Taylor polynomial is a polynomial map with components in `Π^d_p` -/

lemma isPolyMap_zero {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :
    IsPolyMap Q (fun _ : EuclideanSpace ℝ (Fin d) => (0 : G)) :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, by
    funext y
    simp⟩

lemma isPolyMap_smul_const {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : φ ∈ Q) (g : G) : IsPolyMap Q (fun y => φ y • g) :=
  ⟨1, fun _ => φ, fun _ => g, fun _ => hφ, by
    funext y
    simp⟩

lemma isPolyMap_add {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {T₁ T₂ : EuclideanSpace ℝ (Fin d) → G}
    (h₁ : IsPolyMap Q T₁) (h₂ : IsPolyMap Q T₂) : IsPolyMap Q (fun y => T₁ y + T₂ y) := by
  obtain ⟨m₁, φ₁, g₁, hφ₁, rfl⟩ := h₁
  obtain ⟨m₂, φ₂, g₂, hφ₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append φ₁ φ₂, Fin.append g₁ g₂, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
      exact hφ₁ i
    · rw [Fin.append_right]
      exact hφ₂ i
  · funext y
    simp [Fin.sum_univ_add]

lemma isPolyMap_sum {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {ι : Type} (s : Finset ι)
    (T : ι → EuclideanSpace ℝ (Fin d) → G) (h : ∀ i ∈ s, IsPolyMap Q (T i)) :
    IsPolyMap Q (fun y => ∑ i ∈ s, T i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyMap_zero (G := G) Q
  | insert a s ha ih =>
    have h1 : (fun y => ∑ i ∈ insert a s, T i y) = fun y => T a y + ∑ i ∈ s, T i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [h1]
    exact isPolyMap_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Expansion of a multilinear map on the diagonal in the standard basis of `ℝ^d`. -/
lemma multilinear_expand {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin d)) G)
    (u : EuclideanSpace ℝ (Fin d)) :
    A (fun _ => u) = ∑ α : Fin k → Fin d,
      (∏ i, u (α i)) • A (fun i => EuclideanSpace.single (α i) (1 : ℝ)) := by
  classical
  have hu : u = ∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ) := by
    ext b
    simp [Pi.single_apply]
  have h2 : A (fun _ => u) =
      A (fun _ : Fin k => ∑ a : Fin d, u a • EuclideanSpace.single a (1 : ℝ)) := by
    congr 1
    funext _
    exact hu
  rw [h2, A.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [A.map_smul_univ]

/-- The monomial-type functions `y ↦ ∏ᵢ (y_{αᵢ} − c_{αᵢ})` of `k ≤ p` factors lie in `Π^d_p`. -/
lemma shifted_monomial_mem (c : EuclideanSpace ℝ (Fin d)) {k p : ℕ} (hk : k ≤ p)
    (α : Fin k → Fin d) :
    (fun y : EuclideanSpace ℝ (Fin d) => ∏ i, (y (α i) - c (α i))) ∈ PolyLE d p := by
  unfold PolyLE
  refine Submodule.mem_map.mpr
    ⟨∏ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i))), ?_, ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    calc (∏ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i)) :
            MvPolynomial (Fin d) ℝ)).totalDegree
        ≤ ∑ i : Fin k, (MvPolynomial.X (α i) - MvPolynomial.C (c (α i)) :
            MvPolynomial (Fin d) ℝ).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ =>
          (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X _).le
      _ = k := by simp
      _ ≤ p := hk
  · funext y
    simp [polyEval]

/-- The Taylor polynomial of degree `p` is a polynomial map with components in `Π^d_p`. -/
lemma isPolyMap_taylorPoly {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : EuclideanSpace ℝ (Fin d) → G) (p : ℕ) (c : EuclideanSpace ℝ (Fin d))
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (hQ : PolyLE d p ≤ Q) :
    IsPolyMap Q (taylorPoly F p c) := by
  unfold taylorPoly
  refine isPolyMap_sum _ _ fun k hk => ?_
  have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : (fun y : EuclideanSpace ℝ (Fin d) =>
      ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k F c (fun _ => y - c)) =
      fun y => ∑ α : Fin k → Fin d, (∏ i, (y (α i) - c (α i))) •
        (((k.factorial : ℝ))⁻¹ •
          iteratedFDeriv ℝ k F c (fun i => EuclideanSpace.single (α i) (1 : ℝ))) := by
    funext y
    rw [multilinear_expand, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_comm]
    simp
  rw [hexp]
  exact isPolyMap_sum _ _ fun α _ => isPolyMap_smul_const (hQ (shifted_monomial_mem c hk' α)) _

/-! ### The Hölder bound (56) -/

lemma taylorConst_nonneg (p : ℕ) {β : ℝ} (hβ0 : 0 < β) : 0 ≤ taylorConst p β := by
  unfold taylorConst
  exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by positivity)

/-- **Hölder bound (56).** -/
theorem holder_bound {n : ℕ} {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hn : 1 ≤ n)
    (C : Set (EuclideanSpace ℝ (Fin d))) (hCc : IsCompact C) (hCv : Convex ℝ C)
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (hz : ∀ i, z i ∈ C) (huni : IsUnisolvent Q z)
    {ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : IsLagrangeBasis Q z ℓ)
    (F : EuclideanSpace ℝ (Fin d) → G) (Ft : Fin n → G) (τ : ℝ)
    (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (Λ₀ : ℝ) (hΛ₀ : ∀ y ∈ C, ∑ i, |ℓ i y| ≤ Λ₀)
    (p : ℕ) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hPQ : PolyLE d p ≤ Q)
    (hHol : HolderNear C p β L F) (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ C) :
    ‖interpolant ℓ Ft y - F y‖ ≤
      (1 + Λ₀) * taylorConst p β * L * Metric.diam C ^ ((p : ℝ) + β) + Λ₀ * τ := by
  -- the comparison polynomial: the Taylor polynomial at the point `c := y` of `C`
  set c : EuclideanSpace ℝ (Fin d) := y with hc_def
  have hc : c ∈ C := hy
  set B : ℝ := taylorConst p β * L * Metric.diam C ^ ((p : ℝ) + β) with hB
  have hA3 : ∀ w ∈ C, ‖F w - taylorPoly F p c w‖ ≤ B := by
    intro w hw
    have h := HOTrap.lemma_A_3 p β L hβ0 hβ1 hL C hCv F hHol c hc 0 (Nat.zero_le p) (w - c)
      (by simpa using hw)
    rw [norm_iteratedFDeriv_zero] at h
    simp only [add_sub_cancel, Nat.sub_zero] at h
    have hdist : ‖w - c‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hCc.isBounded hw hc
    have hpow : ‖w - c‖ ^ ((p : ℝ) + β) ≤ Metric.diam C ^ ((p : ℝ) + β) :=
      Real.rpow_le_rpow (norm_nonneg _) hdist (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (taylorConst_nonneg p hβ0) hL))
  have hmain := value_bound hn C huni hℓ F Ft τ hFt Λ₀ hΛ₀ (taylorPoly F p c)
    (isPolyMap_taylorPoly F p c hPQ) B B (fun i => hA3 (z i) (hz i))
    (fun w hw => by rw [norm_sub_rev]; exact hA3 w hw) y hy
  calc ‖interpolant ℓ Ft y - F y‖ ≤ B + Λ₀ * (B + τ) := hmain
    _ = (1 + Λ₀) * taylorConst p β * L * Metric.diam C ^ ((p : ℝ) + β) + Λ₀ * τ := by
        rw [hB]
        ring

end HOTrap.InterpolationStability

open HOTrap

theorem solution {d n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hn : 1 ≤ n) (C : Set (EuclideanSpace ℝ (Fin d))) (hCne : C.Nonempty) (hCc : IsCompact C) (hCv : Convex ℝ C)
    (Q : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) (hQ : Q ≤ LinearMap.range (polyEval d))
    (hdim : Module.finrank ℝ Q = n)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (hz : ∀ i, z i ∈ C) (huni : IsUnisolvent Q z)
    (ℓ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hℓ : IsLagrangeBasis Q z ℓ)
    (F : EuclideanSpace ℝ (Fin d) → G) (hF : ContinuousOn F C) (Ft : Fin n → G) (τ : ℝ) (hτ : 0 ≤ τ)
    (hFt : ∀ i, ‖Ft i - F (z i)‖ ≤ τ) (Λ₀ Λ₁ : ℝ)
    (hΛ₀ : ∀ y ∈ C, ∑ i, |ℓ i y| ≤ Λ₀) (hΛ₁ : ∀ y ∈ C, ∑ i, ‖gradient (ℓ i) y‖ ≤ Λ₁) :
    (∀ (T : EuclideanSpace ℝ (Fin d) → G), IsPolyMap Q T → ∀ r M : ℝ, (∀ i, ‖F (z i) - T (z i)‖ ≤ r) →
      (∀ y ∈ C, ‖T y - F y‖ ≤ M) →
      ∀ y ∈ C, ‖interpolant ℓ Ft y - F y‖ ≤ M + Λ₀ * (r + τ)) ∧
    (CkNear C 1 F → ∀ (T : EuclideanSpace ℝ (Fin d) → G), IsPolyMap Q T → ∀ r M : ℝ,
      (∀ i, ‖F (z i) - T (z i)‖ ≤ r) → (∀ y ∈ C, ‖fderiv ℝ T y - fderiv ℝ F y‖ ≤ M) →
      ∀ y ∈ C, ‖fderiv ℝ (interpolant ℓ Ft) y - fderiv ℝ F y‖ ≤ M + Λ₁ * (r + τ)) ∧
    (∀ (p : ℕ) (β L : ℝ), 0 < β → β ≤ 1 → 0 ≤ L → PolyLE d p ≤ Q → HolderNear C p β L F →
      ∀ y ∈ C, ‖interpolant ℓ Ft y - F y‖ ≤
        (1 + Λ₀) * taylorConst p β * L * Metric.diam C ^ ((p : ℝ) + β) + Λ₀ * τ) := by
  refine ⟨fun T hT r M hr hM y hy => ?_, fun _ T hT r M hr hM y hy => ?_,
    fun p β L hβ0 hβ1 hL hPQ hHol y hy => ?_⟩
  · exact HOTrap.InterpolationStability.value_bound hn C huni hℓ F Ft τ hFt Λ₀ hΛ₀ T hT r M hr hM
      y hy
  · exact HOTrap.InterpolationStability.deriv_bound hn C hQ huni hℓ F Ft τ hFt Λ₁ hΛ₁ T hT r M hr
      hM y hy
  · exact HOTrap.InterpolationStability.holder_bound hn C hCc hCv hz huni hℓ F Ft τ hFt Λ₀ hΛ₀
      p β L hβ0 hβ1 hL hPQ hHol y hy
