-- Prove2me | solution 1 for DepthOneCSS.frozen_pair
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:07:28.795458+00:00
-- url     : https://prove2.me/submissions/ee630bdd-e9d2-4486-9b9d-b7827a7e07c4

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

namespace FrozenPairAux

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

/-! ## The layer is diagonal -/

lemma pair_phase (a b : ZMod 2) :
    I ^ a.val * (-I) ^ (a.val * b.val) = I ^ ((a.val : ℤ) - a.val * b.val) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    norm_num [ZMod.val_one]

lemma layer_diag : frozenPairLayer = Matrix.diagonal (fun s => I ^ pairExponent s) := by
  simp only [frozenPairLayer, sGateOn, csDagGateOn, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [pair_phase, pair_phase, pair_phase, pair_phase, ← zpow_add₀ I_ne_zero,
    ← zpow_add₀ I_ne_zero, ← zpow_add₀ I_ne_zero]
  congr 1
  simp only [pairExponent, Fin.sum_univ_four]
  rfl

/-! ## Spans and perps -/

lemma mem_perp {ι : Type*} [Fintype ι] (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma mem_perp_span {ι : Type*} [Fintype ι] (S : Set (BVec ι)) (v : BVec ι) :
    v ∈ perp (Submodule.span (ZMod 2) S) ↔ ∀ s ∈ S, s ⬝ᵥ v = 0 := by
  rw [mem_perp]
  constructor
  · intro h s hs; exact h s (Submodule.subset_span hs)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma frozen_SX_eq : frozenCube.SX =
    Submodule.span (ZMod 2) {(lab [1, 3, 5, 7] : BVec (Fin 8)), lab [2, 4, 6, 8]} := by
  show Submodule.span (ZMod 2) _ = _
  congr 1
  ext v
  simp

lemma frozen_SX {g : BVec (Fin 8)} (hg : g ∈ frozenCube.SX) :
    ∃ c d : ZMod 2, c • (lab [1, 3, 5, 7] : BVec (Fin 8)) + d • lab [2, 4, 6, 8] = g := by
  rw [frozen_SX_eq, Submodule.mem_span_pair] at hg
  exact hg

lemma frozen_perp {x : BVec (Fin 8)} (hx : x ∈ perp frozenCube.SZ) :
    (lab [1, 6, 7, 8] : BVec (Fin 8)) ⬝ᵥ x = 0 ∧
    (lab [2, 5, 6, 7] : BVec (Fin 8)) ⬝ᵥ x = 0 ∧
    (lab [3, 5, 6, 8] : BVec (Fin 8)) ⬝ᵥ x = 0 ∧
    (lab [4, 5, 7, 8] : BVec (Fin 8)) ⬝ᵥ x = 0 := by
  have hx' : x ∈ perp (Submodule.span (ZMod 2) _) := hx
  rw [mem_perp_span] at hx'
  simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hx'
  exact hx'

/-! ## Finite phase checks on the frozen cube -/

lemma F1 : ∀ s : BVec (Fin 8), (lab [1, 6, 7, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    (lab [2, 5, 6, 7] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    (lab [3, 5, 6, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 → (lab [4, 5, 7, 8] : BVec (Fin 8)) ⬝ᵥ s = 0 →
    ∀ c d : ZMod 2,
      pairExponent (s + (c • lab [1, 3, 5, 7] + d • lab [2, 4, 6, 8])) % 4 =
        pairExponent s % 4 := by
  unfold pairExponent lab
  decide +kernel

lemma F2 : ∀ l0 l1 c d : ZMod 2,
    pairExponent (l0 • lab [1, 2, 5, 8] + l1 • lab [1, 3, 4, 8] +
      (c • lab [1, 3, 5, 7] + d • lab [2, 4, 6, 8])) % 4 =
        ((l0.val : ℤ) + l1.val - l0.val * l1.val) % 4 := by
  unfold pairExponent lab
  decide +kernel

lemma I_zpow_mod (m n : ℤ) (h : m % 4 = n % 4) : I ^ m = I ^ n := by
  have hI4 : I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
  rw [← Int.mul_ediv_add_emod m 4, ← Int.mul_ediv_add_emod n 4, h, zpow_add₀ I_ne_zero,
    zpow_add₀ I_ne_zero, _root_.zpow_mul, _root_.zpow_mul, hI4, _root_.one_zpow, _root_.one_zpow]

/-! ## Code space generalities -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma add_self_bvec (g : BVec ι) : g + g = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero (g i)

lemma pauliX_mulVec (g : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliX g *ᵥ ψ) x = ψ (x + g) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  have hgg : g + g = 0 := add_self_bvec g
  have : ∀ y : BVec ι, (x = y + g) ↔ (y = x + g) := by
    intro y
    constructor
    · intro h; rw [h, add_assoc, hgg, add_zero]
    · intro h; rw [h, add_assoc, hgg, add_zero]
  simp_rw [this]
  simp

lemma pauliZ_mulVec (h : BVec ι) (ψ : Vec ι) (x : BVec ι) :
    (pauliZ h *ᵥ ψ) x = (-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x := by
  simp [pauliZ, mulVec_diagonal]

lemma mem_codeSpace (C : CSSCode ι) (ψ : Vec ι) :
    ψ ∈ codeSpace C ↔ (∀ g ∈ C.SX, pauliX g *ᵥ ψ = ψ) ∧ (∀ h ∈ C.SZ, pauliZ h *ᵥ ψ = ψ) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma codeSpace_supp (C : CSSCode ι) {ψ : Vec ι} (hψ : ψ ∈ codeSpace C) {x : BVec ι}
    (hx : x ∉ perp C.SZ) : ψ x = 0 := by
  rw [mem_perp] at hx
  push_neg at hx
  obtain ⟨h, hh, hne⟩ := hx
  have h1 : h ⬝ᵥ x = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hne
  have := congrFun (((mem_codeSpace C ψ).1 hψ).2 h hh) x
  rw [pauliZ_mulVec, h1] at this
  have h2 : ((1 : ZMod 2)).val = 1 := rfl
  rw [h2, pow_one] at this
  linear_combination -this / 2

lemma diag_preserves (C : CSSCode ι) (D : BVec ι → ℂ)
    (hD : ∀ x ∈ perp C.SZ, ∀ g ∈ C.SX, D (x + g) = D x) :
    PreservesCode C (Matrix.diagonal D) := by
  intro ψ hψ
  have hψ' := hψ
  rw [mem_codeSpace] at hψ' ⊢
  obtain ⟨hX, hZ⟩ := hψ'
  constructor
  · intro g hg
    funext x
    rw [pauliX_mulVec, mulVec_diagonal, mulVec_diagonal]
    have hinv : ψ (x + g) = ψ x := by rw [← pauliX_mulVec g ψ x, hX g hg]
    rw [hinv]
    by_cases hx : x ∈ perp C.SZ
    · rw [hD x hx g hg]
    · rw [codeSpace_supp C hψ hx, mul_zero, mul_zero]
  · intro h hh
    funext x
    rw [pauliZ_mulVec, mulVec_diagonal]
    have := congrFun (hZ h hh) x
    rw [pauliZ_mulVec] at this
    calc (-1 : ℂ) ^ (h ⬝ᵥ x).val * (D x * ψ x) = D x * ((-1 : ℂ) ^ (h ⬝ᵥ x).val * ψ x) := by
          ring
      _ = D x * ψ x := by rw [this]

end General

lemma preserves : PreservesCode frozenCube frozenPairLayer := by
  rw [layer_diag]
  apply diag_preserves
  intro x hx g hg
  obtain ⟨c, d, hcd⟩ := frozen_SX hg
  obtain ⟨h1, h2, h3, h4⟩ := frozen_perp hx
  apply I_zpow_mod
  rw [← hcd]
  exact F1 _ h1 h2 h3 h4 c d

lemma action (lam : BVec (Fin 2)) :
    frozenPairLayer *ᵥ logicalState frozenCube frozenXbar lam =
      (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
        logicalState frozenCube frozenXbar lam := by
  rw [layer_diag]
  funext x
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold logicalState
  split_ifs with h
  · rw [mul_one, mul_one]
    apply I_zpow_mod
    obtain ⟨c, d, hcd⟩ := frozen_SX h
    have hx : x = ∑ j, lam j • frozenXbar j + (x - ∑ j, lam j • frozenXbar j) := by abel
    rw [hx, ← hcd, Fin.sum_univ_two]
    exact F2 _ _ c d
  · rw [mul_zero, mul_zero]

end FrozenPairAux

open FrozenPairAux in
theorem solution :
    frozenPairLayer = Matrix.diagonal (fun s => I ^ pairExponent s) ∧
    PreservesCode frozenCube frozenPairLayer ∧
    ∀ lam : BVec (Fin 2),
      frozenPairLayer *ᵥ logicalState frozenCube frozenXbar lam =
        (I ^ (((lam 0).val : ℤ) + (lam 1).val - (lam 0).val * (lam 1).val)) •
          logicalState frozenCube frozenXbar lam :=
  ⟨layer_diag, preserves, action⟩
