-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Cyclic.DegreeSix.envelope
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:12.100223+00:00
-- url     : https://prove2.me/submissions/2c6286dc-fc84-4321-b637-363fe3bb5df7

import Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
import Definitions.hex_f2.hex_8a.Def_OAI_NumberTheory_Beal_Jets
import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local
import Definitions.hex_5e.hex_76.Def_OAI_NumberTheory_Beal_PrimitiveSum
import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSix
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic

-- inlined from OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-! ## Constants -/

/-! ## Active primes -/

variable {s : Bool} {m M : ℝ}

/-! ## Inactive primes -/

/-! ## Local calculations -/

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-! ## Archimedean estimate -/

/-! ## Envelope -/

end DegreeSix

open DegreeSix

end OAI.NumberTheory.Beal.Cyclic

section
open OAI OAI.NumberTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeSix Real
variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}
variable {s : Bool} {m M : ℝ}
variable {x y : PadicAlgCl p.val} {X Y : ℤ}
theorem solution {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y+x)/(y-x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y+x)*(y-x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u^2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

end
