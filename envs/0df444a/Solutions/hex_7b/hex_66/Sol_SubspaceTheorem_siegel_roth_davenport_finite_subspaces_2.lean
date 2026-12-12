-- Prove2me | solution 2 for SubspaceTheorem.siegel_roth_davenport_finite_subspaces
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T05:42:18.147063+00:00
-- url     : https://prove2.me/submissions/9319d91c-c5da-4a4d-927e-79670d675757
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice
import Theorems.hex_7e.hex_14.Thm_SubspaceTheorem_compound_matrix_plucker_duality
import Theorems.hex_04.hex_25.Thm_SubspaceTheorem_compound_lattice_penultimate_gap
import Theorems.hex_95.hex_2e.Thm_SubspaceTheorem_davenport_compound_weight_shifting
import Theorems.hex_e9.hex_75.Thm_SubspaceTheorem_fixed_weight_penultimate_hyperplanes_finite
import Theorems.hex_fd.hex_7c.Thm_SubspaceTheorem_bounded_scale_gap_subspaces_finite

/-!
# Propositions in the finite-subspaces reduction

Each proposition reproduces the specified public signature,
including the generated weight shift in the final target.
They introduce no facts about the matrices.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Algebraic compound forms and recovery of the small subspace from its hyperplane.
Source https://prove2.me/theorems/7e14447c-110a-4195-9dbd-b4f93d73ed01 -/
def minors_and_recovery : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1),
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    2 ≤ N ∧
    (compoundMatrixFin (r := r) L_inf).det = 1 ∧
    (∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) L_inf i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      (compoundMatrixFin (r := r) (L_p p)).det = 1 ∧
      ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) (L_p p) i j)) ∧
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) = Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤

/-- The compound-frame construction and its final gap.
Source https://prove2.me/theorems/04259a3d-6139-5225-9e4a-5810b76aea53 -/
def compound_gap : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (_htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
    let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
    ((∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0) ∧
    ∃ (hN : 2 ≤ N) (Q_sep : ℕ) (C0' c1' : ℝ),
      2 ≤ Q_sep ∧ 0 < C0' ∧ 0 < c1' ∧
      ∀ (Q : ℕ), Q_sep ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun s => (v j s : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
          LinearIndependent ℚ w ∧
          (∀ j : Fin N, 0 < μ j) ∧
          Monotone μ ∧
          (∏ j : Fin N, μ j ≤ C0') ∧
          (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) ∧
          (∀ j : Fin N, IsSIntVec S (w j)) ∧
          (∀ j i : Fin N, |(compoundMatrixFin (r := r) L_inf).mulVec (fun s => (w j s : ℝ)) i| ≤
            μ j * (Q : ℝ) ^ (E_inf i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin N, ‖(compoundMatrixFin (r := r) (L_p p)).mulVec (fun s => (w j s : ℚ_[p])) i‖ ≤
              (Q : ℝ) ^ (E_p p i : ℝ)) ∧
          Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) = compoundHyperplaneFin hkn v

/-- Integer changes of basis and a product-one archimedean scaling.
Source https://prove2.me/theorems/952ed9d5-f577-5739-a999-b8b20770221a -/
def scale_selection : Prop :=
  ∀
    (N : ℕ) (_hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' c1' δ1 : ℝ) (_hC0' : 0 < C0') (_hc1' : 0 < c1') (_hδ1 : 0 < δ1),
    ∃ (Q_shift : ℕ) (C3 : ℝ),
      2 ≤ Q_shift ∧ 0 < C3 ∧
      ∀ (Q : ℕ), Q_shift ≤ Q → ∀ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
        LinearIndependent ℚ w →
        (∀ j : Fin N, 0 < μ j) →
        Monotone μ →
        (∏ j : Fin N, μ j ≤ C0') →
        (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) →
        (∀ j : Fin N, IsSIntVec S (w j)) →
        (∀ j i : Fin N, |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ μ j * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        ∃ (ρ : Fin N → ℝ) (w' : Fin (N - 1) → Fin N → ℚ),
          (∀ i : Fin N, 0 < ρ i) ∧
          (∏ i : Fin N, ρ i = 1) ∧
          (∀ i : Fin N, μ ⟨0, by omega⟩ ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ ⟨0, by omega⟩ ^ N) ∧
          LinearIndependent ℚ w' ∧
          Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf.mulVec (fun r => (w' j r : ℝ)) i| ≤
              C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ))

/-- Finiteness of the penultimate hyperplanes at a fixed rational weight.
Source https://prove2.me/theorems/e9754e80-116f-513f-94fe-1c1750bb86f9 -/
def finite_hyperplanes : Prop :=
  ∀
    (N : ℕ) (_hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin N → ℚ) (e_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, e_inf i) + (∑ p ∈ S, ∑ i : Fin N, e_p p i) = 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (Q0 : ℕ) (ℋ : Finset (Submodule ℚ (Fin N → ℚ))),
      2 ≤ Q0 ∧
      (∀ H ∈ ℋ, H ≠ ⊤) ∧
      ∀ (Q : ℕ), Q0 ≤ Q → ∀ (w : Fin (N - 1) → Fin N → ℚ),
        LinearIndependent ℚ w →
        (∀ j : Fin (N - 1), IsSIntVec S (w j)) →
        (∀ j : Fin (N - 1), ∀ i : Fin N,
          |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j : Fin (N - 1), ∀ i : Fin N,
            ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        Submodule.span ℚ (Set.range w) ∈ ℋ

/-- The bounded-range gap result for all ranks in the original space.
Source https://prove2.me/theorems/fd7ca8e7-80d2-5ca8-9575-4e778e6cb8ac -/
def bounded_scales : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (_hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 Q_max : ℕ) (_hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T_small : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_small, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q → Q < Q_max →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_small, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V

/-- Finiteness of gap subspaces in the original space at every scale.
Source https://prove2.me/theorems/7b66a341-050a-49c4-bd05-809f4e81e520 -/
def finite_subspaces : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (_hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (_hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V

end SubspaceTheorem

/-!
# Denominator bounds for the grid

At a prime dividing a reduced denominator, the local norm is the
corresponding prime-power factor of the denominator.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- A prime factor of the reduced denominator determines the entire local norm. -/
private theorem grid_norm_of_dvd_den (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ≠ 0)
    (hd : p ∣ x.den) : ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (x.den.factorization p) := by
  have hp : p.Prime := Fact.out
  have hn : ¬ p ∣ x.num.natAbs :=
    fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd x.reduced
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx, padicValRat_def, padicValInt,
    padicValNat.eq_zero_of_not_dvd hn, Nat.factorization_def _ hp]
  simp only [Nat.cast_zero, zero_sub, neg_neg, zpow_natCast, Rat.cast_pow, Rat.cast_natCast]

/-- Uniform local bounds control every reduced denominator of an integral vector away from the listed primes. -/
theorem sIntVec_den_le_pow {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (w : Fin N → ℚ)
    (hw : IsSIntVec S w) (U : ℝ) (hU : 1 ≤ U)
    (hn : ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i : Fin N, ‖(w i : ℚ_[p])‖ ≤ U) :
    ∀ i : Fin N, ((w i).den : ℝ) ≤ U ^ S.card := by
  intro i
  obtain ⟨d, hd, hdS, hz⟩ := hw
  obtain ⟨z, hz⟩ := hz i
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfrac : w i = (z : ℚ) / (d : ℚ) :=
    (eq_div_iff hdq).mpr (by rwa [mul_comm])
  have hzdiv : w i = Rat.divInt z (d : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hfrac
  have hdvd : (w i).den ∣ d := by
    rw [hzdiv]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z (d : ℤ))
  have hmem (p : ℕ) (hp : p ∈ (w i).den.primeFactors) :
      p.Prime ∧ p ∣ (w i).den := (Nat.mem_primeFactors_of_ne_zero (w i).den_nz).mp hp
  have hsub : (w i).den.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpp, hpd⟩ := hmem p hp
    exact hdS p hpp (hpd.trans hdvd)
  calc
    ((w i).den : ℝ) =
        ∏ p ∈ (w i).den.primeFactors, (p : ℝ) ^ ((w i).den.factorization p) := by
      have hf : (w i).den.factorization.prod (· ^ ·) = (w i).den := by
        simp [(w i).den_nz]
      simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun n : ℕ => (n : ℝ)) hf.symm
    _ ≤ ∏ _ ∈ (w i).den.primeFactors, U := by
      refine Finset.prod_le_prod (fun p _ => by positivity) ?_
      intro p hp
      obtain ⟨hpp, hpd⟩ := hmem p hp
      let : Fact p.Prime := ⟨hS p (hsub hp)⟩
      have hi : w i ≠ 0 := by
        intro he
        rw [he, Rat.den_zero] at hpd
        exact hpp.ne_one (Nat.dvd_one.mp hpd)
      rw [← grid_norm_of_dvd_den p (w i) hi hpd]
      exact hn p (hsub hp) i
    _ = U ^ (w i).den.primeFactors.card := Finset.prod_const U
    _ ≤ _ := pow_le_pow_right₀ hU (Finset.card_le_card hsub)

end SubspaceTheorem

/-!
# A lower bound for the real scaling parameter

Inverse matrices bound each coordinate in the real and p-adic
norms. The reduced denominator then controls the real norm from
below at a nonzero coordinate.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- A row of the inverse turns bounds on transformed coordinates into a bound on one coordinate. -/
private theorem grid_inverse_mulVec_norm_le {𝕜 : Type*} [NormedField 𝕜] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.det ≠ 0) (v : Fin N → 𝕜) (T : ℝ)
    (hT : ∀ j, ‖A.mulVec v j‖ ≤ T) (i : Fin N) :
    ‖v i‖ ≤ (∑ j, ‖(A⁻¹) i j‖) * T := by
  have he : A⁻¹.mulVec (A.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  calc
    ‖v i‖ = ‖∑ j, (A⁻¹) i j * (A.mulVec v j)‖ := by
      exact congrArg (fun z : Fin N → 𝕜 => ‖z i‖) he.symm
    _ ≤ ∑ j, ‖(A⁻¹) i j * (A.mulVec v j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖(A⁻¹) i j‖ * T := by
      exact Finset.sum_le_sum (fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hT j) (norm_nonneg _))
    _ = _ := Finset.sum_mul _ _ _ |>.symm

/-- A single natural number bounds all values of a real family on a finite type. -/
private theorem grid_finite_bound {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ B : ℕ, ∀ i, x i ≤ (B : ℝ) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ i, |x i|)
  refine ⟨B, fun i => (le_abs_self _).trans (le_trans ?_ hB.le)⟩
  exact Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)

/-- A nonzero rational has absolute value at least the reciprocal of its reduced denominator. -/
private theorem grid_den_mul_abs_ge_one (x : ℚ) (hx : x ≠ 0) :
    1 ≤ (x.den : ℝ) * |(x : ℝ)| := by
  have hd : (x.den : ℝ) > 0 := by exact_mod_cast x.pos
  have hn : 1 ≤ x.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
  have he : (x.den : ℝ) * |(x : ℝ)| = (x.num.natAbs : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hd, Nat.cast_natAbs, Int.cast_abs]
    exact mul_div_cancel₀ _ hd.ne'
  rw [he]
  exact_mod_cast hn

/-- The scaling parameter is bounded below by a fixed inverse power of the grid variable. -/
theorem grid_mu_lower {N : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ) (h_inf : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (h_p : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ) :
    ∃ Q₀ M : ℕ, 2 ≤ Q₀ ∧
      ∀ (Q : ℕ), Q₀ ≤ Q → ∀ (w : Fin N → ℚ) (μ : ℝ),
        w ≠ 0 → 0 < μ → IsSIntVec S w →
        (∀ i, |L_inf.mulVec (fun j => (w j : ℝ)) i| ≤
          μ * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i, ‖(L_p p).mulVec (fun j => (w j : ℚ_[p])) i‖ ≤
            (Q : ℝ) ^ (E_p p i : ℝ)) →
        1 ≤ μ * (Q : ℝ) ^ M := by
  let E : Fin N ⊕ (↥S × Fin N) → ℝ
    | .inl i => E_inf i
    | .inr (p, i) => (E_p p.val i : ℝ)
  let row : Fin N ⊕ (↥S × Fin N) → ℝ
    | .inl i => ∑ j, ‖(L_inf⁻¹) i j‖
    | .inr (p, i) =>
      let : Fact p.val.Prime := ⟨hS p.val p.property⟩
      ∑ j, ‖((L_p p.val)⁻¹) i j‖
  obtain ⟨A, hA⟩ := grid_finite_bound E
  obtain ⟨C, hC⟩ := grid_finite_bound row
  refine ⟨max 2 C, (A+1)*(S.card+1), le_max_left _ _, ?_⟩
  intro Q hQ w μ hw hμ hwS hreal hlocal
  have hQ₂ : 2 ≤ Q := (le_max_left 2 C).trans hQ
  have hQ₁ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hCQ : (C : ℝ) ≤ Q := by exact_mod_cast (le_max_right 2 C).trans hQ
  let U := (Q : ℝ) ^ (A+1)
  have hU : 1 ≤ U := one_le_pow₀ hQ₁
  have hpowers (e : Fin N ⊕ (↥S × Fin N)) : (Q : ℝ) ^ (E e) ≤ (Q : ℝ) ^ A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ₁ (hA e)
  have hpadic (p : ℕ) (hp : p ∈ S) :
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i : Fin N, ‖(w i : ℚ_[p])‖ ≤ U := by
    let : Fact p.Prime := ⟨hS p hp⟩
    intro i
    have ht (j : Fin N) : ‖(L_p p).mulVec (fun k => (w k : ℚ_[p])) j‖ ≤ (Q : ℝ)^A :=
      (hlocal p hp j).trans (hpowers (.inr (⟨p, hp⟩, j)))
    calc
      _ ≤ row (.inr (⟨p, hp⟩, i)) * (Q : ℝ)^A :=
        grid_inverse_mulVec_norm_le (L_p p) (h_p p hp) (fun j => (w j : ℚ_[p])) _ ht i
      _ ≤ (Q : ℝ) * (Q : ℝ)^A :=
        mul_le_mul_of_nonneg_right ((hC (.inr (⟨p, hp⟩, i))).trans hCQ) (by positivity)
      _ = U := (pow_succ' _ _).symm
  have hrealBound (i : Fin N) : |(w i : ℝ)| ≤ μ * U := by
    have ht (j : Fin N) : ‖L_inf.mulVec (fun k => (w k : ℝ)) j‖ ≤ μ*(Q : ℝ)^A :=
      (Real.norm_eq_abs _).le.trans ((hreal j).trans
        (mul_le_mul_of_nonneg_left (hpowers (.inl j)) hμ.le))
    calc
      _ = ‖(w i : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ row (.inl i) * (μ * (Q : ℝ)^A) :=
        grid_inverse_mulVec_norm_le L_inf h_inf (fun j => (w j : ℝ)) _ ht i
      _ ≤ (Q : ℝ) * (μ * (Q : ℝ)^A) :=
        mul_le_mul_of_nonneg_right ((hC (.inl i)).trans hCQ) (by positivity)
      _ = μ*U := by
        dsimp only [U]
        rw [pow_succ']
        ring
  obtain ⟨i, hi⟩ : ∃ i : Fin N, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  calc
    1 ≤ ((w i).den : ℝ) * |(w i : ℝ)| := grid_den_mul_abs_ge_one _ hi
    _ ≤ U^S.card * (μ*U) :=
      mul_le_mul (sIntVec_den_le_pow hS w hwS U hU hpadic i)
        (hrealBound i) (abs_nonneg _) (by positivity)
    _ = μ * (Q : ℝ)^((A+1)*(S.card+1)) := by
      rw [pow_mul]
      change U^S.card * (μ*U) = μ*U^(S.card+1)
      rw [pow_succ U S.card]
      ring

end SubspaceTheorem

/-!
# A rational grid with a prescribed sum

Integer floors give finitely many possible vectors in a bounded box.
A rational correction at one coordinate restores the prescribed sum
while preserving the lower approximation at each coordinate.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- A bounded box admits a finite one-sided rational approximation with a prescribed sum. -/
theorem rational_sum_grid {N : ℕ} (hN : 0 < N)
    (B : ℚ) (H ε : ℝ) (hε : 0 < ε) :
    ∃ Grid : Finset (Fin N → ℚ),
      (∀ q ∈ Grid, (∑ i : Fin N, q i) = B) ∧
      ∀ y : Fin N → ℝ, (∀ i, |y i| ≤ H) →
        (∑ i : Fin N, y i) ≤ (B : ℝ) →
        ∃ q ∈ Grid, ∀ i, y i - ε ≤ (q i : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (1/ε)
  have hKpos : (0 : ℝ) < K := (by positivity : 0 < 1/ε).trans hK
  have hmesh : 1/(K : ℝ) < ε := by
    apply (div_lt_iff₀ hKpos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hK
  obtain ⟨U, hU⟩ := exists_nat_gt ((K : ℝ)*H+1)
  let T := Finset.Icc (-(U : ℤ)) (U : ℤ)
  let z : Fin N := ⟨0, hN⟩
  let raw (a : Fin N → ↥T) (i : Fin N) : ℚ := ((a i : ℤ) : ℚ)/(K : ℚ)
  let balanced (a : Fin N → ↥T) (i : Fin N) : ℚ :=
    raw a i + if i = z then B-(∑ j : Fin N, raw a j) else 0
  let Grid : Finset (Fin N → ℚ) := Finset.univ.image balanced
  have hsum (a : Fin N → ↥T) : (∑ i : Fin N, balanced a i) = B := by
    have hcorr : (∑ i : Fin N, if i = z then B-(∑ j : Fin N, raw a j) else 0) =
        B-(∑ j : Fin N, raw a j) := by
      rw [Finset.sum_eq_single z]
      · rw [if_pos rfl]
      · intro i _ hi
        rw [if_neg hi]
      · simp
    simp only [balanced, Finset.sum_add_distrib, hcorr]
    ring
  refine ⟨Grid, ?_, ?_⟩
  · intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    exact hsum a
  intro y hy hB
  let a (i : Fin N) : ℤ := ⌊(K : ℝ)*y i⌋
  have ha (i : Fin N) : a i ∈ T := by
    apply Finset.mem_Icc.mpr
    have hup : ((a i : ℤ) : ℝ) ≤ (K : ℝ)*y i := Int.floor_le _
    have hlo : (K : ℝ)*y i < ((a i : ℤ) : ℝ)+1 := Int.lt_floor_add_one _
    have hright := mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).2 hKpos.le
    have hleft := mul_le_mul_of_nonneg_left (abs_le.mp (hy i)).1 hKpos.le
    have hr : ((a i : ℤ) : ℝ) ≤ U := by linarith only [hup, hright, hU]
    have hl : -(U : ℝ) ≤ ((a i : ℤ) : ℝ) := by
      rw [mul_neg] at hleft
      linarith only [hleft, hU, hlo]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  let v (i : Fin N) : ↥T := ⟨a i, ha i⟩
  have hraw (i : Fin N) : ((raw v i : ℚ) : ℝ) = ((a i : ℤ) : ℝ)/(K : ℝ) := by
    simp only [raw, v, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hlow (i : Fin N) : ((raw v i : ℚ) : ℝ) ≤ y i := by
    rw [hraw, div_le_iff₀ hKpos, mul_comm]
    exact Int.floor_le _
  have hnear (i : Fin N) : y i-ε ≤ ((raw v i : ℚ) : ℝ) := by
    have hn : (K : ℝ)*y i < ((a i : ℤ) : ℝ)+1 := Int.lt_floor_add_one _
    have h := (lt_div_iff₀ hKpos).mpr (by rwa [mul_comm] : y i*(K : ℝ) < ((a i : ℤ) : ℝ)+1)
    rw [add_div, ← hraw] at h
    linarith only [h, hmesh]
  have hsum_le : ((∑ j : Fin N, raw v j : ℚ) : ℝ) ≤ (B : ℝ) := by
    push_cast
    exact (Finset.sum_le_sum (fun i _ => hlow i)).trans hB
  have hdef : 0 ≤ B-(∑ j : Fin N, raw v j) := sub_nonneg.mpr (by exact_mod_cast hsum_le)
  refine ⟨balanced v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
  intro i
  dsimp only [balanced]
  by_cases hi : i = z
  · rw [if_pos hi, Rat.cast_add]
    exact (hnear i).trans (le_add_of_nonneg_right (by exact_mod_cast hdef))
  · simpa only [if_neg hi, add_zero] using hnear i

end SubspaceTheorem

/-!
# A finite grid for shifted weights

A uniform lower bound on the gauge bounds the normalized logarithms
of all scaling factors. The product of the factors controls the sum
of the shifted weights. The rational mesh then leaves a fixed margin
in the exponent.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- The logarithm of a finite product of positive coordinates is the sum of their logarithms. -/
private theorem log_scale_product {N : ℕ} (ρ : Fin N → ℝ) (hρ : ∀ i, 0 < ρ i)
    (S : Finset (Fin N)) :
    Real.log (∏ i ∈ S, ρ i) = ∑ i ∈ S, Real.log (ρ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Real.log_mul (hρ i).ne' (Finset.prod_pos fun j _ => hρ j).ne', ih]

/-- A lower gauge bound gives a rational grid with a uniform remaining exponent margin. -/
theorem shifted_weight_grid_of_gauge_bound {N : ℕ} (hN : 0 < N)
    (B : ℚ) (E : Fin N → ℝ) (hE : (∑ i : Fin N, E i) = (B : ℝ))
    (C0 C3 δ1 M : ℝ) (hC0 : 0 < C0) (hC3 : 0 < C3)
    (hδ1 : 0 < δ1) (hM : 0 ≤ M) :
    ∃ (Q_grid : ℕ) (δ' : ℝ) (Grid : Finset (Fin N → ℚ)),
      2 ≤ Q_grid ∧ 0 < δ' ∧ δ' = δ1 / (3 * (N : ℝ)) ∧
      (∀ q ∈ Grid, (∑ i : Fin N, q i) = B) ∧
      ∀ (Q : ℕ), Q_grid ≤ Q → ∀ (μ : ℝ) (ρ : Fin N → ℝ),
        0 < μ → (Q : ℝ) ^ (-M) ≤ μ →
        (∀ i : Fin N, μ ^ N / C0 ≤ ρ i ∧ ρ i ≤ C0 / μ ^ N) →
        (1 ≤ ∏ i : Fin N, ρ i) →
        ∃ q ∈ Grid, ∀ i : Fin N,
          C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E i) / ρ i) ≤
            (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q i : ℝ) := by
  let ε := δ1/(3*(N : ℝ))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let R := M*(N : ℝ)+1
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hM hNpos.le) zero_le_one
  let H := |R|+∑ i : Fin N, |E i|
  obtain ⟨Grid, hgrid, hround⟩ := rational_sum_grid hN B H ε hε
  let T := Real.exp (Real.log C3/ε)
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt (max 2 (max C0 T))
  have hQ₀₂ : (2 : ℕ) < Q₀ := by
    exact_mod_cast (le_max_left (2 : ℝ) (max C0 T)).trans_lt hQ₀
  refine ⟨Q₀, ε, Grid, hQ₀₂.le, hε, rfl, hgrid, ?_⟩
  intro Q hQ μ ρ hμ hμlow hρ hprod
  have hQ₂ : (2 : ℝ) ≤ Q := by exact_mod_cast hQ₀₂.le.trans hQ
  have hQone : (1 : ℝ) < Q := one_lt_two.trans_le hQ₂
  have hQpos : (0 : ℝ) < Q := zero_lt_one.trans hQone
  let L := Real.log (Q : ℝ)
  have hL : 0 < L := Real.log_pos hQone
  have hQt : max 2 (max C0 T) ≤ (Q : ℝ) := hQ₀.le.trans (by exact_mod_cast hQ)
  have hQ_c : C0 ≤ (Q : ℝ) :=
    (le_max_left C0 T).trans ((le_max_right _ _).trans hQt)
  have hQ_t : T ≤ (Q : ℝ) :=
    (le_max_right C0 T).trans ((le_max_right _ _).trans hQt)
  have hC3log : Real.log C3 ≤ ε*L := by
    have hh := Real.log_le_log (Real.exp_pos _) hQ_t
    change Real.log (Real.exp (Real.log C3/ε)) ≤ L at hh
    rw [Real.log_exp] at hh
    simpa only [mul_comm L ε] using (div_le_iff₀ hε).mp hh
  have hC0log : Real.log C0 ≤ L := Real.log_le_log hC0 hQ_c
  have hμlog : -M*L ≤ Real.log μ := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hQpos _) hμlow
    rwa [Real.log_rpow hQpos] at hh
  have hscaled : -(M*(N : ℝ))*L ≤ (N : ℝ)*Real.log μ := by
    calc
      _ = (N : ℝ) * (-M * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hμlog hNpos.le
  have hρpos (i : Fin N) : 0 < ρ i :=
    (div_pos (pow_pos hμ N) hC0).trans_le (hρ i).1
  have hlo (i : Fin N) : -R ≤ Real.log (ρ i)/L := by
    apply (le_div_iff₀ hL).mpr
    have hh := Real.log_le_log (div_pos (pow_pos hμ N) hC0) (hρ i).1
    rw [Real.log_div (pow_ne_zero _ hμ.ne') hC0.ne', Real.log_pow] at hh
    dsimp only [R]
    linarith only [hh, hscaled, hC0log]
  have hup (i : Fin N) : Real.log (ρ i)/L ≤ R := by
    apply (div_le_iff₀ hL).mpr
    have hh := Real.log_le_log (hρpos i) (hρ i).2
    rw [Real.log_div hC0.ne' (pow_ne_zero _ hμ.ne'), Real.log_pow] at hh
    dsimp only [R]
    linarith only [hh, hscaled, hC0log]
  let y (i : Fin N) := E i - Real.log (ρ i)/L
  have hy (i : Fin N) : |y i| ≤ H := by
    calc
      _ ≤ |E i| + |Real.log (ρ i)/L| := abs_sub _ _
      _ ≤ (∑ j : Fin N, |E j|)+R := add_le_add
        (Finset.single_le_sum (fun j _ => abs_nonneg (E j)) (Finset.mem_univ i))
        (abs_le.mpr ⟨hlo i, hup i⟩)
      _ = H := by
        dsimp only [H]
        rw [abs_of_nonneg hR, add_comm]
  have hsumρ : 0 ≤ ∑ i : Fin N, Real.log (ρ i) := by
    rw [← log_scale_product ρ hρpos Finset.univ]
    exact Real.log_nonneg hprod
  have hysum : (∑ i : Fin N, y i) ≤ (B : ℝ) := by
    dsimp only [y]
    rw [Finset.sum_sub_distrib, hE, ← Finset.sum_div]
    exact sub_le_self _ (div_nonneg hsumρ hL.le)
  obtain ⟨q, hq, hqnear⟩ := hround y hy hysum
  refine ⟨q, hq, ?_⟩
  intro i
  have hleft : 0 < C3 * (Q : ℝ)^(-δ1/(N : ℝ)) * ((Q : ℝ)^(E i)/ρ i) :=
    mul_pos (mul_pos hC3 (Real.rpow_pos_of_pos hQpos _))
      (div_pos (Real.rpow_pos_of_pos hQpos _) (hρpos i))
  have hright : 0 < (Q : ℝ)^(-ε)*(Q : ℝ)^(q i : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hQpos _) (Real.rpow_pos_of_pos hQpos _)
  apply (Real.log_le_log_iff hleft hright).mp
  rw [Real.log_mul (mul_pos hC3 (Real.rpow_pos_of_pos hQpos _)).ne'
      (div_pos (Real.rpow_pos_of_pos hQpos _) (hρpos i)).ne',
    Real.log_mul hC3.ne' (Real.rpow_pos_of_pos hQpos _).ne',
    Real.log_div (Real.rpow_pos_of_pos hQpos _).ne' (hρpos i).ne',
    Real.log_mul (Real.rpow_pos_of_pos hQpos _).ne' (Real.rpow_pos_of_pos hQpos _).ne']
  simp only [Real.log_rpow hQpos]
  have hδ : δ1/(N : ℝ) = 3*ε := by dsimp only [ε]; ring
  rw [neg_div, hδ]
  have hshift : y i*L = E i*L-Real.log (ρ i) := by
    dsimp only [y]
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
  have hsmall := mul_le_mul_of_nonneg_right (hqnear i) hL.le
  rw [sub_mul, hshift] at hsmall
  change Real.log C3 + (-(3*ε))*L + (E i*L-Real.log (ρ i)) ≤
    -ε*L+(q i : ℝ)*L
  linarith only [hC3log, hsmall]

end SubspaceTheorem

/-!
# A grid on the conserved weight hyperplane

The product inequality supplies the missing upper bound on the
sum of the logarithmic shifts. Equality holds in the application.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- A finite rational grid suffices when the scales have product at least one. -/
theorem normalized_grid
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' C3 δ1 : ℝ) (hC0' : 0 < C0') (hC3 : 0 < C3) (hδ1 : 0 < δ1) :
    ∃ (Q_grid : ℕ) (δ' : ℝ) (Grid : Finset (Fin N → ℚ)),
      2 ≤ Q_grid ∧ 0 < δ' ∧
      (∀ q ∈ Grid, (∑ i : Fin N, q i) + (∑ p ∈ S, ∑ i : Fin N, E_p p i) = 0) ∧
      ∀ (Q : ℕ), Q_grid ≤ Q → ∀ (w0 : Fin N → ℚ) (μ0 : ℝ) (ρ : Fin N → ℝ),
        w0 ≠ 0 → 0 < μ0 → IsSIntVec S w0 →
        (∀ i : Fin N, |L_inf.mulVec (fun r => (w0 r : ℝ)) i| ≤ μ0 * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin N, ‖(L_p p).mulVec (fun r => (w0 r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        (∀ i : Fin N, μ0 ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ0 ^ N) →
        (1 ≤ ∏ i : Fin N, ρ i) →
        ∃ q ∈ Grid, ∀ i : Fin N,
          C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i) ≤
            (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q i : ℝ) := by
  have hi : L_inf.det ≠ 0 := by rw [hL_inf_det]; exact one_ne_zero
  have hp : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0 :=
    fun p _ hp => by rw [hL_p_det p hp]; exact one_ne_zero
  obtain ⟨Q₀, M, hQ₀, hmu⟩ := grid_mu_lower S hS L_inf hi L_p hp E_inf E_p
  let B : ℚ := -(∑ p ∈ S, ∑ i : Fin N, E_p p i)
  have he : (∑ i : Fin N, E_inf i) = (B : ℝ) := by
    dsimp only [B]
    push_cast
    exact eq_neg_of_add_eq_zero_left hsum
  obtain ⟨Q₁, δ, G, _, hδ, _, hsumG, hG⟩ :=
    shifted_weight_grid_of_gauge_bound (by omega : 0 < N) B E_inf he C0' C3 δ1 M
      hC0' hC3 hδ1 (Nat.cast_nonneg _)
  refine ⟨max Q₀ Q₁, δ, G, hQ₀.trans (le_max_left _ _), hδ, ?_, ?_⟩
  · intro q hq
    rw [hsumG q hq]
    exact neg_add_cancel _
  intro Q hQ w μ ρ hw hμ hs hv hloc hb hprod
  have h₀ : Q₀ ≤ Q := (le_max_left _ _).trans hQ
  have hq : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  apply hG Q ((le_max_right _ _).trans hQ) μ ρ hμ _ hb hprod
  rw [Real.rpow_neg hq.le, Real.rpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hq _)]
  exact hmu Q h₀ w μ hw hμ hs hv hloc

end SubspaceTheorem

/-!
# The large-scale argument at a fixed rank

We use the compound-space reduction of Prove2Me submission
82359ab3-712e-4d40-b680-a8ebdc167d24. The grid is proved here
using the scaling product supplied by the shifting step.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- At each fixed gap, finitely many proper spaces realize all large-scale spans. -/
theorem gap_at_rank (dual : minors_and_recovery) (lift : compound_gap)
    (shift : scale_selection) (finite : finite_hyperplanes)
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) (hdet : L.det = 1)
    (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hpa : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (P p i j))
    (hpd : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (P p).det = 1)
    (a : Fin n → ℝ) (b : ℕ → Fin n → ℚ)
    (hsum : (∑ i, a i) + (∑ p ∈ S, ∑ i, (b p i : ℝ)) = 0)
    (C c δ : ℝ) (hC : 0 < C) (hc : 0 < c) (hd : 0 < δ) :
    ∃ (Q₀ : ℕ) (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ Q : ℕ, Q₀ ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (d : Fin n → ℝ),
        LinearIndependent ℚ v → (∀ j, 0 < d j) → Monotone d →
        (∏ j, d j ≤ C) →
        (c * (Q : ℝ) ^ δ ≤ d ⟨k, hkn⟩ / d ⟨k - 1, by omega⟩) →
        (∀ j, IsSIntVec S (v j)) →
        (∀ j i, |L.mulVec (fun z => (v j z : ℝ)) i| ≤ d j * (Q : ℝ) ^ a i) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i, ‖(P p).mulVec (fun z => (v j z : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (b p i : ℝ)) →
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∈ T := by
  classical
  let N := Fintype.card (Fin (n-k) ↪o Fin n)
  let A := compoundMatrixFin (r := n-k) L
  let B : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p] :=
    fun p => compoundMatrixFin (r := n-k) (P p)
  let e : Fin N → ℝ := compoundWeightReal (r := n-k) a
  let f : ℕ → Fin N → ℚ := fun p => compoundWeightRat (r := n-k) (b p)
  obtain ⟨hN, hA, ha, hB, recover, hr⟩ :=
    dual n hn k hk hkn S hS L halg hdet P hpa hpd
  have hb : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (B p).det = 1 :=
    fun p _ hp => (hB p hp).1
  obtain ⟨hzero, _, Q₁, C₁, c₁, _, hC₁, hc₁, liftAt⟩ :=
    lift n hn k hk hkn S hS L hdet P hpd a b hsum C c δ hC hc hd
  obtain ⟨Q₂, C₂, _, hC₂, shiftAt⟩ :=
    shift N hN S hS A hA B hb e f hzero C₁ c₁ δ hC₁ hc₁ hd
  obtain ⟨Q₃, ε, G, _, hε, hg, gridAt⟩ :=
    normalized_grid N hN S hS A hA B hb e f hzero C₁ C₂ δ hC₁ hC₂ hd
  have byWeight := fun u : ↥G => finite N hN S hS A ha hA B
    (fun p _ hp => (hB p hp).2) hb u.1 f (hg u.1 u.2) ε hε
  choose start planes _ _ cover using byWeight
  let pool := G.attach.biUnion planes
  refine ⟨max (max Q₁ Q₂) (max Q₃ (G.attach.sup start)),
    (pool.image recover).filter (· ≠ ⊤), fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro Q hQ v d hi hpos hmono hprod hgap hint hinf hfin
  simp only [max_le_iff] at hQ
  obtain ⟨w, μ, hw, hμ, hm, hP, hD, hs, hu, hq, hspan⟩ :=
    liftAt Q hQ.1.1 v d hi hpos hmono hprod hgap hint hinf hfin
  obtain ⟨ρ, u, _, hnorm, hbox, independent, hspace, hs', hu', hq'⟩ :=
    shiftAt Q hQ.1.2 w μ hw hμ hm hP hD hs hu hq
  let j : Fin N := ⟨0, by omega⟩
  obtain ⟨q, hqG, hqle⟩ :=
    gridAt Q hQ.2.1 (w j) (μ j) ρ (hw.ne_zero j) (hμ j) (hs j) (hu j)
      (fun p hp => hq p hp j) hbox hnorm.ge
  let y : ↥G := ⟨q, hqG⟩
  have hy : start y ≤ Q := (Finset.le_sup (Finset.mem_attach G y)).trans hQ.2.2
  have hmem := cover y Q hy u independent hs'
    (fun j i => (hu' j i).trans (hqle i)) hq'
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨Submodule.span ℚ (Set.range u), ?_, ?_⟩, (hr v hi).2⟩
  · exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_attach G y, hmem⟩
  · rw [hspace, hspan]
    exact (hr v hi).1

end SubspaceTheorem

/-!
# A finite family of rational subspaces for all gap ranks

Combine the fixed-rank construction with the bounded-scale result.
The two compound-matrix claims, the change of scales, the bounded
range and the fixed-weight hyperplane theorem are explicit premises.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Shifting all real rows equally cancels the signed total of the weights. -/
private theorem sum_after_shift {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ)
    (e : Fin n → ℚ) (f : ℕ → Fin n → ℚ) :
    (∑ i : Fin n, ((e i : ℝ) +
      (-(((∑ i, e i) + ∑ p ∈ S, ∑ i, f p i : ℚ) : ℝ)) / (n : ℝ))) +
        (∑ p ∈ S, ∑ i, (f p i : ℝ)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, mul_div_cancel₀ _ hn']
  push_cast
  ring

/-- The finite-subspaces target follows from the other five nodes and the proved grid. -/
theorem finite_from_normalization (dual : minors_and_recovery) (lift : compound_gap)
    (shift : scale_selection) (finite : finite_hyperplanes)
    (bounded : bounded_scales) : finite_subspaces := by
  classical
  intro n hn S hS L halg hdet P hpa hpd e f η hη hsum H hH C c δ hC hc hd a
  let I := Finset.Ico 1 n
  have ranks := fun k : ↥I => gap_at_rank dual lift shift finite n k hn
    (Finset.mem_Ico.mp k.2).1 (Finset.mem_Ico.mp k.2).2 S hS L halg hdet P hpa hpd
    a f (sum_after_shift hn S e f) C c δ hC hc hd
  choose start spaces proper atLarge using ranks
  let U := I.attach.sup start
  obtain ⟨T, hT, atSmall⟩ :=
    bounded n hn S hS L hdet P hpd e f η hη hsum H U hH C c δ hC hc hd
  refine ⟨T ∪ I.attach.biUnion spaces, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_union.mp hV with h | h
    · exact hT _ h
    obtain ⟨k, _, h⟩ := Finset.mem_biUnion.mp h
    exact proper k V h
  intro Q hQ v d k hk hkn hi hpos hmono hprod hscale hgap hint hinf hfin _
  rcases lt_or_ge Q U with h | h
  · obtain ⟨V, hv, hle⟩ := atSmall Q hQ h v d k hk hkn hi hpos hmono hprod
      hscale hgap hint hinf hfin
    exact ⟨V, Finset.mem_union_left _ hv, hle⟩
  let r : ↥I := ⟨k, Finset.mem_Ico.mpr ⟨hk, hkn⟩⟩
  have hr : start r ≤ Q := (Finset.le_sup (Finset.mem_attach I r)).trans h
  have hv := atLarge r Q hr v d hi hpos hmono hprod hgap hint hinf hfin
  exact ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r, Finset.mem_attach I r, hv⟩), le_rfl⟩

end SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  exact SubspaceTheorem.finite_from_normalization
    SubspaceTheorem.compound_matrix_plucker_duality
    SubspaceTheorem.compound_lattice_penultimate_gap
    SubspaceTheorem.davenport_compound_weight_shifting
    SubspaceTheorem.fixed_weight_penultimate_hyperplanes_finite
    SubspaceTheorem.bounded_scale_gap_subspaces_finite
    n hn S hS L_inf hL_inf_alg hL_inf_det L_p hL_p_alg hL_p_det
    e_inf e_p η hη hsum H1 hH1 C0 c1 δ1 hC0 hc1 hδ1
