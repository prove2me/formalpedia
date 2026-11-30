-- Prove2me | solution 1 for UnaryParityLifting.Exact.averaging_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:01:15.955665+00:00
-- url     : https://prove2.me/submissions/46b19dd3-0740-4b56-814e-7bb9e6f1c739

import Mathlib
import Definitions.hex_45.hex_41.Def_UnaryParityLifting_Exact_averaging

open UnaryParityLifting.Exact

namespace AVGAux

theorem sum_prod_blocks {m N : ℕ} (f : Fin N → (Fin m → Bool) → ℝ) :
    ∑ X : Fin N × Fin m → Bool, ∏ i, f i (fun j => X (i, j)) = ∏ i, ∑ x, f i x := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry (Fin N) (Fin m) Bool) _ _ (fun X => rfl)

theorem indicator_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool)
    (X : Fin N × Fin m → Bool) :
    (if X ∈ blockFiber g z then (1:ℝ) else 0) =
      ∏ i, (if g (fun j => X (i, j)) = z i then (1:ℝ) else 0) := by
  simp only [blockFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h i => by rw [← h]; rfl, fun h => funext fun i => h i⟩

theorem card_blockFiber {m N : ℕ} (g : (Fin m → Bool) → Bool) (z : Fin N → Bool) :
    ((blockFiber g z).card : ℝ) = ∏ i, ((gadgetFiber g (z i)).card : ℝ) := by
  have h1 : ((blockFiber g z).card : ℝ) = ∑ X, (if X ∈ blockFiber g z then (1:ℝ) else 0) := by
    rw [Finset.sum_boole]; simp
  rw [h1]
  simp_rw [indicator_blockFiber]
  rw [sum_prod_blocks (fun i x => if g x = z i then (1:ℝ) else 0)]
  congr 1; funext i
  rw [Finset.sum_boole]; simp [gadgetFiber]

theorem gadgetFiber_nonempty {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (b : Bool) : 0 < (gadgetFiber g b).card := by
  obtain ⟨x, hx⟩ := hg b
  exact Finset.card_pos.2 ⟨x, by simp [gadgetFiber, hx]⟩

theorem card_blockFiber_pos {m N : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g)
    (z : Fin N → Bool) : (0:ℝ) < (blockFiber g z).card := by
  rw [card_blockFiber]
  exact Finset.prod_pos fun i _ => by exact_mod_cast gadgetFiber_nonempty g hg (z i)

end AVGAux

namespace AVGAux

theorem le_cubeSup {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) (x : V → Bool) :
    |f x| ≤ cubeSup f := by
  unfold cubeSup
  have : (⟨|f x|, abs_nonneg (f x)⟩ : NNReal) ≤
      Finset.univ.sup (fun z => (⟨|f z|, abs_nonneg (f z)⟩ : NNReal)) :=
    Finset.le_sup (f := fun z => (⟨|f z|, abs_nonneg (f z)⟩ : NNReal)) (Finset.mem_univ x)
  exact this

theorem cubeSup_le {V : Type*} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) (M : ℝ)
    (hM0 : 0 ≤ M) (h : ∀ x, |f x| ≤ M) : cubeSup f ≤ M := by
  unfold cubeSup
  have : Finset.univ.sup (fun z => (⟨|f z|, abs_nonneg (f z)⟩ : NNReal)) ≤ ⟨M, hM0⟩ :=
    Finset.sup_le fun z _ => h z
  exact this

end AVGAux

theorem solution (m N : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) :
    (∀ f h : (Fin N × Fin m → Bool) → ℝ,
      average g (fun X => f X + h X) = fun z => average g f z + average g h z) ∧
    (∀ (a : ℝ) (f : (Fin N × Fin m → Bool) → ℝ),
      average g (fun X => a * f X) = fun z => a * average g f z) ∧
    (∀ f : (Fin N × Fin m → Bool) → ℝ,
      (∀ X, 0 ≤ f X) → ∀ z, 0 ≤ average g f z) ∧
    (∀ a : ℝ, average g (fun _ : Fin N × Fin m → Bool => a) = fun _ => a) ∧
    (∀ f : (Fin N × Fin m → Bool) → ℝ, cubeSup (average g f) ≤ cubeSup f) ∧
    (∀ φ : (Fin N → Bool) → ℝ,
      average g (fun X => φ (blockMap g X)) = φ) := by
  have hpos := AVGAux.card_blockFiber_pos g hg (N := N)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f h; funext z; unfold average; rw [Finset.sum_add_distrib, add_div]
  · intro a f; funext z; unfold average; rw [← Finset.mul_sum, mul_div_assoc]
  · intro f hf z; unfold average
    exact div_nonneg (Finset.sum_nonneg fun X _ => hf X) (Nat.cast_nonneg _)
  · intro a; funext z; unfold average
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [(hpos z).ne']
  · intro f
    apply AVGAux.cubeSup_le
    · unfold cubeSup; exact NNReal.coe_nonneg _
    intro z
    unfold average
    rw [abs_div, abs_of_pos (hpos z), div_le_iff₀ (hpos z)]
    calc |∑ X ∈ blockFiber g z, f X| ≤ ∑ X ∈ blockFiber g z, |f X| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ X ∈ blockFiber g z, cubeSup f := Finset.sum_le_sum fun X _ => AVGAux.le_cubeSup f X
      _ = cubeSup f * (blockFiber g z).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro φ; funext z; unfold average
    have : ∑ X ∈ blockFiber g z, φ (blockMap g X) = ∑ X ∈ blockFiber g z, φ z := by
      apply Finset.sum_congr rfl
      intro X hX
      simp only [blockFiber, Finset.mem_filter] at hX
      rw [hX.2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    field_simp [(hpos z).ne']
