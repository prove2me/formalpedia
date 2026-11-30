-- Prove2me | solution 1 for WeilConjectures.exists_qladic_lower_half_vconj_of_dim_ge_three
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:32:29.666237+00:00
-- url     : https://prove2.me/submissions/9a317380-e90f-479a-a93e-7b2d8c09eb41
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_2e.hex_66.Thm_WeilConjectures_exists_qladic_lower_half_conj_dual_of_dim_ge_three
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_exists_vconj_of_conj_dual

open AlgebraicGeometry CategoryTheory Polynomial
open WeilConjectures

/-!
Alpoge wormhole for $n\ge 3$ (`ac416eb5`):
geometric conj-dual package (weak Lefschetz / hyperplane section, MSC 14F20/14C17)
+ shared LA child `exists_vconj_of_conj_dual` (MSC 15).
-/

theorem solution (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (hn : 3 ≤ n)
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    ∃ (V : ℕ → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (Padic ℓ) (V i))
      (_ : ∀ i, Module.Finite (Padic ℓ) (V i))
      (F : ∀ i, V i ≃ₗ[Padic ℓ] V i)
      (gMid : V n ≃ₗ[Padic ℓ] V n),
      (∀ m : ℕ, 0 < m →
        (pointCount p f m : Padic ℓ) =
          1 + ((Nat.card k : Padic ℓ) ^ n) ^ m +
            (-1 : Padic ℓ) ^ n *
              LinearMap.trace (Padic ℓ) (V n) ((F n : V n →ₗ[Padic ℓ] V n) ^ m) +
            ∑ i ∈ Finset.Ico 1 n,
              (-1 : Padic ℓ) ^ i *
                (LinearMap.trace (Padic ℓ) (V i) ((F i : V i →ₗ[Padic ℓ] V i) ^ m) +
                 ((Nat.card k : Padic ℓ) ^ n) ^ m *
                   LinearMap.trace (Padic ℓ) (V i) (((F i).symm : V i →ₗ[Padic ℓ] V i) ^ m))) ∧
      (gMid.conj (F n : V n →ₗ[Padic ℓ] V n) =
        (((Nat.card k : Padic ℓ) ^ n) • ((F n).symm : V n →ₗ[Padic ℓ] V n))) ∧
      (∀ i, 1 ≤ i → i ≤ n → ∃ W : ℤ[X], W.Monic ∧ aeval (F i : V i →ₗ[Padic ℓ] V i) W = 0 ∧
        ∀ z : ℂ, aeval z W = 0 → ‖z‖ = (Nat.card k : ℝ) ^ ((i : ℝ) / 2)) := by
  obtain ⟨V, hVAdd, hVMod, hVFin, F, eMid, htr, he, hW⟩ :=
    WeilConjectures.exists_qladic_lower_half_conj_dual_of_dim_ge_three p k n hn X f hproj ℓ hℓp
  let _ : ∀ i, AddCommGroup (V i) := hVAdd
  let _ : ∀ i, Module (Padic ℓ) (V i) := hVMod
  let _ : ∀ i, Module.Finite (Padic ℓ) (V i) := hVFin
  obtain ⟨gMid, hg⟩ :=
    WeilConjectures.exists_vconj_of_conj_dual (F n) ((Nat.card k : Padic ℓ) ^ n) eMid he
  exact ⟨V, hVAdd, hVMod, hVFin, F, gMid, htr, hg, hW⟩
