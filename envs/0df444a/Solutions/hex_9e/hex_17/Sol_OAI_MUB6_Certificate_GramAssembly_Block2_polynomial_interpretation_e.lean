-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramAssembly.Block2.polynomial_interpretation_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T03:49:47.643881+00:00
-- url     : https://prove2.me/submissions/4dad25c0-d3ea-471a-8617-5a206ca29873

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_f9.hex_f7.Def_OAIQ106E004
import Definitions.hex_43.hex_40.Def_OAIQ106E023
import Definitions.hex_a6.hex_09.Def_OAIQ106E042
import Definitions.hex_ce.hex_8b.Def_OAIQ106E044
import Definitions.hex_fe.hex_9b.Def_OAIQ106E054
import Definitions.hex_39.hex_08.Def_OAIQ106E151
import Definitions.hex_51.hex_eb.Def_OAIQ106E153
import Definitions.hex_e2.hex_5a.Def_OAIQ106E170
import Definitions.hex_c4.hex_f3.Def_OAIQ106E172
import Theorems.hex_1a.hex_10.Thm_OAI_MUB6_Certificate_GramAssembly_Block2_polynomial_eval_e
import Theorems.hex_9a.hex_98.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval10_5_e
import Theorems.hex_05.hex_7d.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval5_0_e
import Theorems.hex_e5.hex_f1.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval5_1_e
import Theorems.hex_f4.hex_e5.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval5_2_e
import Theorems.hex_c7.hex_11.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval5_3_e
import Theorems.hex_3f.hex_10.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval5_4_e
import Theorems.hex_f7.hex_24.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval7_5_e
import Theorems.hex_2d.hex_13.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval8_5_e
import Theorems.hex_f3.hex_5e.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEval9_5_e
import Theorems.hex_80.hex_da.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow0_e
import Theorems.hex_f2.hex_b6.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow10_e
import Theorems.hex_6e.hex_4d.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow1_e
import Theorems.hex_d8.hex_ba.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow2_e
import Theorems.hex_40.hex_35.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow3_e
import Theorems.hex_e1.hex_0c.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow4_e
import Theorems.hex_be.hex_07.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow6_e
import Theorems.hex_0e.hex_d5.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow7_e
import Theorems.hex_28.hex_4c.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow8_e
import Theorems.hex_34.hex_0e.Thm_OAI_MUB6_Certificate_GramEntries_Block2_entryEvalRow9_e

section
-- module Solutions.OAIQ106_MUB.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mathematical definitions for the exact Fourier companion.

The character normalization is exactly 1/6, not an unnormalized sum.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_ne_zero {z : ℂ} (hz : Complex.normSq z = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem character_add (x : Coord → ℂ) (hx : ∀ i, x i ≠ 0) (a b : Charge) :
    character x (a + b) = character x a * character x b := by
  simp only [character, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Fourier_Characters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_inv_eq_conj {z : ℂ} (hz : Complex.normSq z = 1) : z⁻¹ = conj z := by
  simp [Complex.inv_def, hz]

theorem character_neg (x : Coord → ℂ) (hx : ∀ i, Complex.normSq (x i) = 1)
    (a : Charge) : character x (-a) = conj (character x a) := by
  simp only [character, Pi.neg_apply, zpow_neg, map_prod, map_zpow₀]
  apply Finset.prod_congr rfl
  intro i _
  rw [← unit_inv_eq_conj (hx i), inv_zpow]

theorem g_neg {H : CMatrix} (hH : IsHadamard H) (a : Charge) :
    g H (-a) = conj (g H a) := by
  simp only [g, character_neg _ (fun i => hH.1 i _) a, map_mul, map_sum,
    map_inv₀, map_ofNat]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_Transitions
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem sqrt_six_square : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  have h : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

theorem sqrt_six_normSq : Complex.normSq (Real.sqrt 6 : ℂ) = 6 := by
  rw [Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

theorem transition_column_inner (b c d : Basis) (k l : Coord) :
    (∑ i, conj (transition b c i k) * transition b d i l) =
      6 * inner ℂ (c k) (d l) := by
  have hterm (i : Coord) : conj (transition b c i k) * transition b d i l =
      6 * (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by
    simp only [transition, map_mul, Complex.conj_ofReal, inner_conj_symm]
    calc
      _ = (Real.sqrt 6 : ℂ) ^ 2 *
        (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by ring
      _ = _ := by rw [sqrt_six_square]
  simp_rw [hterm]
  rw [← Finset.mul_sum, b.sum_inner_mul_inner]

theorem transition_isHadamard {m : ℕ} (B : Fin m → Basis) (hB : IsMUBFamily B)
    (r s : Fin m) (hrs : r ≠ s) : IsHadamard (transition (B r) (B s)) := by
  refine ⟨?_, ?_⟩
  · intro i k
    rw [transition, map_mul, sqrt_six_normSq, hB r s hrs i k]
    norm_num
  · ext i j
    change (∑ k, conj (transition (B r) (B s) k i) * transition (B r) (B s) k j) =
      (6 : ℂ) * (if i = j then 1 else 0)
    rw [transition_column_inner, (B s).inner_eq_ite]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_CompleteFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem relativeMatrix_isHadamard (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (s : Coord) : IsHadamard (relativeMatrix B r s) :=
  transition_isHadamard B hB r (r.succAbove s) (r.ne_succAbove s)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Averages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace MUB6

theorem average_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → ℝ) : average (f ∘ e) = average f := by
  simp only [average, Fintype.card_congr e, Function.comp_apply, e.sum_comp]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_AverageAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem average_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    average f = average g := by
  congr 1
  exact funext h

theorem average_mul (c : ℝ) (f : ι → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_sum (f : ι → κ → ℝ) :
    average (fun i => ∑ k, f i k) = ∑ k, average (fun i => f i k) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_prod (f : ι × κ → ℝ) :
    average f = average (fun i => average (fun k => f (i, k))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Sampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite sampling identities. The splitting theorem below is the counting
step behind contraction of an order-one row; it is independent of the values
of the matrix entries and uses no certificate data. -/

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

variable {A B V : Type*} [Fintype A] [Fintype B] [AddCommMonoid V]

theorem sum_injective_extension {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) =
      ∑ e : Fin p ↪ B, ∑ b : {b // b ∉ Set.range e}, f e b := by
  classical
  have h := (Equiv.embeddingFinSucc p B).sum_comp
    (fun x : Σ e : Fin p ↪ B, {b // b ∉ Set.range e} => f x.1 x.2)
  simpa [dropFirst, Fintype.sum_sigma] using h

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_SamplingAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

theorem unused_card {p n : ℕ} (e : Fin p ↪ Fin n)
    [Fintype {i // i ∉ Set.range e}] :
    Fintype.card {i // i ∉ Set.range e} = n - p := by
  rw [Fintype.card_subtype_compl]
  have hr : Fintype.card {i // i ∈ Set.range e} = p := by
    rw [Fintype.card_range, Fintype.card_fin]
  rw [hr, Fintype.card_fin]

theorem embedding_succ_card (p n : ℕ) :
    Fintype.card (Fin (p + 1) ↪ Fin n) =
      Fintype.card (Fin p ↪ Fin n) * (n - p) := by
  rw [Fintype.card_congr (Equiv.embeddingFinSucc p (Fin n)), Fintype.card_sigma]
  simp only [unused_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem sum_dropFirst {p n : ℕ} (f : (Fin p ↪ Fin n) → ℝ) :
    (∑ e : Fin (p + 1) ↪ Fin n, f (dropFirst e)) =
      (n - p : ℕ) * ∑ e, f e := by
  have hs := sum_injective_extension (fun e (_ : Fin n) => f e)
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]

/-- Deleting a coordinate of a uniform injection leaves a uniform injection. -/
theorem average_dropFirst {p n : ℕ} (hp : p < n) (f : (Fin p ↪ Fin n) → ℝ) :
    average (fun e : Fin (p + 1) ↪ Fin n => f (dropFirst e)) = average f := by
  have hd : ((n - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
  unfold average
  rw [embedding_succ_card, Nat.cast_mul, sum_dropFirst, mul_inv_rev]
  calc
    _ = (((n - p : ℕ) : ℝ)⁻¹ * (n - p : ℕ)) *
        ((Fintype.card (Fin p ↪ Fin n) : ℝ)⁻¹ * ∑ e, f e) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd, one_mul]

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_EmbeddedCharge
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem embedCharge_outside {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) (i : Coord)
    (hi : i ∉ Set.range ρ) : embedCharge ρ a i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem embedCharge_neg {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    embedCharge ρ (-a) = -embedCharge ρ a := by
  funext i
  by_cases hi : i ∈ Set.range ρ
  · obtain ⟨j, rfl⟩ := hi
    simp
  · simp [Pi.neg_apply, embedCharge_outside ρ _ i hi]

theorem character_embedCharge {p : ℕ} (x : Coord → ℂ) (ρ : Fin p ↪ Coord)
    (a : Fin p → ℤ) : character x (embedCharge ρ a) = ∏ i, x (ρ i) ^ a i := by
  symm
  apply Fintype.prod_of_injective ρ ρ.injective (fun i => x (ρ i) ^ a i)
    (fun i => x i ^ embedCharge ρ a i)
  · intro i hi
    rw [embedCharge_outside ρ a i hi, zpow_zero]
  · intro i
    rw [embedCharge_apply]

theorem rowFourier_eq_g {p : ℕ} (H : CMatrix) (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ a = g H (embedCharge ρ a) := by
  simp only [rowFourier, g, character_embedCharge]

theorem rowFourier_neg {p : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ (-a) = conj (rowFourier H ρ a) := by
  rw [rowFourier_eq_g, embedCharge_neg, g_neg hH, rowFourier_eq_g]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem rowFourier_row_permutation {p : ℕ} (H : CMatrix) (a : Fin p → ℤ)
    (σ : Equiv.Perm (Fin p)) (ρ : Fin p ↪ Coord) :
    rowFourier H ρ (a ∘ σ) =
      rowFourier H (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) a := by
  unfold rowFourier
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Equiv.embeddingCongr_apply, Function.Embedding.congr_apply,
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => H (ρ (σ.symm i)) k ^ a i)

theorem mixedMoment_row_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin p)) :
    mixedMoment B (fun i j => A (σ i) j) label = mixedMoment B A label := by
  apply average_congr
  intro r
  have h (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) :
      mixedIntegrand B (fun i j => A (σ i) j) label r ρ τ =
        mixedIntegrand B A label r (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) τ := by
    apply Finset.prod_congr rfl
    intro j _
    exact rowFourier_row_permutation _ (fun i => A i j) σ ρ
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ (Equiv.refl Coord))
    (fun ρ : Fin p ↪ Coord => average (fun τ : Fin l ↪ Coord =>
      (mixedIntegrand B A label r ρ τ).re))

theorem mixedMoment_label_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin l)) :
    mixedMoment B A (σ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  have h (τ : Fin l ↪ Coord) : mixedIntegrand B A (σ ∘ label) r ρ τ =
      mixedIntegrand B A label r ρ (Equiv.embeddingCongr σ.symm (Equiv.refl Coord) τ) := by
    rfl
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ.symm (Equiv.refl Coord))
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem mixedMoment_unused_first_label {p n l : ℕ} (hl : l < 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) :
    mixedMoment B A (Fin.succ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  change average (fun τ : Fin (l + 1) ↪ Coord =>
    (mixedIntegrand B A label r ρ (Sampling.dropFirst τ)).re) = _
  exact Sampling.average_dropFirst hl
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedLabelEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6

/-- Injective renaming, including adding unused labels, preserves the moment. -/
theorem mixedMoment_label_embedding {p n l k : ℕ} (hk : k ≤ 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (e : Fin l ↪ Fin k) (label : Fin n → Fin l) :
    mixedMoment B A (e ∘ label) = mixedMoment B A label := by
  have hcard : l ≤ k := by
    simpa using Fintype.card_le_of_injective e e.injective
  induction k generalizing l with
  | zero =>
      have hl : l = 0 := Nat.eq_zero_of_le_zero hcard
      subst l
      have he : e ∘ label = label := funext fun j => Fin.elim0 (label j)
      rw [he]
  | succ k ih =>
      by_cases hl : l = k + 1
      · subst l
        let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective e
          ⟨e.injective, Finite.surjective_of_injective e.injective⟩
        exact mixedMoment_label_permutation B A label σ
      · have hlk : l ≤ k := by omega
        let f : Fin l ↪ Fin k := Fin.castLEEmb hlk
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
          (fun i => (f i).succ) e (fun _ _ h => f.injective (Fin.succ_inj.mp h)) e.injective
        have he : e ∘ label = σ ∘ (Fin.succ ∘ (f ∘ label)) := by
          funext j
          exact (hσ (label j)).symm
        rw [he, mixedMoment_label_permutation,
          mixedMoment_unused_first_label (show k < 6 by omega)]
        exact ih (by omega) f label hlk

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedShifts
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem mixedIntegrand_three {l : ℕ} (B : Fin 7 → Basis) (a b c : Charge)
    (s t u : Fin l) (r : Fin 7) (ρ : Coord ↪ Coord) (τ : Fin l ↪ Coord) :
    mixedIntegrand B (tripleCharges a b c) ![s, t, u] r ρ τ =
      g (sampledMatrix B r ρ (τ s)) a * g (sampledMatrix B r ρ (τ t)) b *
        g (sampledMatrix B r ρ (τ u)) c := by
  simp [mixedIntegrand, tripleCharges, Fin.prod_univ_succ, rowFourier, g, character,
    sampledMatrix, mul_assoc]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_AuxiliaryGram
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Auxiliary-column Gram matrices

The functions in manuscript §4 are interpreted, with the same sampled
column in all factors. Real Gram forms are nonnegative for any real positive
semidefinite coefficient matrix. No numerical certificate is assumed here.
-/

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix

namespace MUB6

section RealGram
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

lemma realGram_sum_left (F : ι → Ω → ℂ) (G : Ω → ℂ) :
    realGram (fun ω => ∑ i, F i ω) G = ∑ i, realGram (F i) G := by
  simp only [realGram, Finset.sum_mul, Complex.re_sum, average_sum]

lemma realGram_sum_right (F : Ω → ℂ) (G : ι → Ω → ℂ) :
    realGram F (fun ω => ∑ i, G i ω) = ∑ i, realGram F (G i) := by
  simp only [realGram, map_sum, Finset.mul_sum, Complex.re_sum, average_sum]

lemma realGram_smul_left (c : ℝ) (F G : Ω → ℂ) :
    realGram (fun ω => (c : ℂ) * F ω) G = c * realGram F G := by
  simp only [realGram, mul_assoc, Complex.re_ofReal_mul, average_mul]

lemma realGram_smul_right (c : ℝ) (F G : Ω → ℂ) :
    realGram F (fun ω => (c : ℂ) * G ω) = c * realGram F G := by
  simp only [realGram, map_mul, Complex.conj_ofReal]
  simp_rw [mul_left_comm (F _) (c : ℂ), Complex.re_ofReal_mul]
  exact average_mul c _

lemma realGram_weighted_sum {κ : Type*} [Fintype κ]
    (c : ι → ℝ) (d : κ → ℝ) (F : ι → Ω → ℂ) (G : κ → Ω → ℂ) :
    realGram (fun ω => ∑ i, (c i : ℂ) * F i ω)
      (fun ω => ∑ j, (d j : ℂ) * G j ω) =
        ∑ i, ∑ j, c i * d j * realGram (F i) (G j) := by
  simp only [realGram_sum_left, realGram_sum_right, realGram_smul_left,
    realGram_smul_right, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring

lemma realGram_symm (F G : Ω → ℂ) : realGram F G = realGram G F := by
  apply average_congr
  intro ω
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end RealGram

lemma average_column_re (f : Coord → ℂ) :
    average (fun k => (f k).re) = ((6 : ℂ)⁻¹ * ∑ k, f k).re := by
  norm_num [average, Complex.mul_re, Complex.re_sum]

lemma auxiliaryCharacter_product (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (a v : Charge) (ω : AuxiliarySample) :
    auxiliaryCharacter B (-a) ω * conj (auxiliaryCharacter B (-v) ω) =
      auxiliaryCharacter B (v - a) ω := by
  let x : Coord → ℂ := fun i => relativeMatrix B ω.1 (ω.2.2.1 0) (ω.2.1 i) ω.2.2.2
  have hx (i : Coord) : Complex.normSq (x i) = 1 :=
    (relativeMatrix_isHadamard B hB ω.1 _).1 _ _
  change character x (-a) * conj (character x (-v)) = character x (v - a)
  rw [character_neg x hx v, Complex.conj_conj, sub_eq_add_neg,
    character_add x (fun i => unit_ne_zero (hx i))]
  ring

lemma elementaryAuxiliary_product (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) (ω : AuxiliarySample) :
    elementaryAuxiliary B s a ω * conj (elementaryAuxiliary B t v ω) =
      rowFourier (relativeMatrix B ω.1 (ω.2.2.1 s)) ω.2.1 a *
      rowFourier (relativeMatrix B ω.1 (ω.2.2.1 t)) ω.2.1 (-v) *
      auxiliaryCharacter B (v - a) ω := by
  simp only [elementaryAuxiliary, map_mul]
  rw [← rowFourier_neg (relativeMatrix_isHadamard B hB ω.1 _) ω.2.1 v]
  have h := auxiliaryCharacter_product B hB a v ω
  calc
    _ = (rowFourier (relativeMatrix B ω.1 (ω.2.2.1 s)) ω.2.1 a *
        rowFourier (relativeMatrix B ω.1 (ω.2.2.1 t)) ω.2.1 (-v)) *
        (auxiliaryCharacter B (-a) ω * conj (auxiliaryCharacter B (-v) ω)) := by ring
    _ = _ := by rw [h]

lemma elementaryAuxiliary_column_average (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) (r : Fin 7) (ρ τ : Coord ↪ Coord) :
    average (fun k => (elementaryAuxiliary B s a (r, ρ, τ, k) *
      conj (elementaryAuxiliary B t v (r, ρ, τ, k))).re) =
      (rowFourier (relativeMatrix B r (τ s)) ρ a *
        rowFourier (relativeMatrix B r (τ t)) ρ (-v) *
        rowFourier (relativeMatrix B r (τ 0)) ρ (v - a)).re := by
  simp_rw [elementaryAuxiliary_product B hB]
  rw [average_column_re]
  simp only [auxiliaryCharacter, rowFourier, character]
  rw [← Finset.mul_sum]
  congr 1
  ring

/-- Integrating out the common column gives a three-factor mixed moment. -/
theorem elementaryAuxiliary_gram (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Coord) (a v : Charge) :
    realGram (elementaryAuxiliary B s a) (elementaryAuxiliary B t v) =
      mixedMoment B (gramCharges a v) (gramLabels s t) := by
  simp only [realGram, average_prod]
  unfold mixedMoment
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  apply average_congr
  intro τ
  rw [elementaryAuxiliary_column_average B hB]
  change _ = (mixedIntegrand B (tripleCharges a (-v) (v - a)) ![s, t, 0] r ρ τ).re
  rw [mixedIntegrand_three]
  rfl

private lemma pair_labels_relabel (B : Fin 7 → Basis) (a v : Charge)
    (q : Fin 3 → Fin 2) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (pairLabelEmbedding s ∘ q) =
      mixedMoment B (gramCharges a v) (pairLabelEmbedding 0 ∘ q) :=
  (mixedMoment_label_embedding (by decide) B _ (pairLabelEmbedding s) q).trans
    (mixedMoment_label_embedding (by decide) B _ (pairLabelEmbedding 0) q).symm

lemma gramMoment_zero_succ (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels 0 s.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 0 1) := by
  have h := pair_labels_relabel B a v ![1, 0, 1] s
  have hs : pairLabelEmbedding s ∘ ![1, 0, 1] = gramLabels 0 s.succ := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![1, 0, 1] = gramLabels 0 1 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_zero (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ 0) =
      mixedMoment B (gramCharges a v) (gramLabels 1 0) := by
  have h := pair_labels_relabel B a v ![0, 1, 1] s
  have hs : pairLabelEmbedding s ∘ ![0, 1, 1] = gramLabels s.succ 0 := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![0, 1, 1] = gramLabels 1 0 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_self (B : Fin 7 → Basis) (a v : Charge) (s : Fin 5) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ s.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 1 1) := by
  have h := pair_labels_relabel B a v ![0, 0, 1] s
  have hs : pairLabelEmbedding s ∘ ![0, 0, 1] = gramLabels s.succ s.succ := by
    funext j
    fin_cases j <;> rfl
  have h0 : pairLabelEmbedding 0 ∘ ![0, 0, 1] = gramLabels 1 1 := by
    funext j
    fin_cases j <;> rfl
  rwa [hs, h0] at h

lemma gramMoment_succ_distinct (B : Fin 7 → Basis) (a v : Charge) (s t : Fin 5)
    (hst : s ≠ t) :
    mixedMoment B (gramCharges a v) (gramLabels s.succ t.succ) =
      mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
  have h := mixedMoment_label_embedding (by decide) B (gramCharges a v)
    (tripleLabelEmbedding s t hst) id
  have h0 := mixedMoment_label_embedding (by decide) B (gramCharges a v)
    (tripleLabelEmbedding 0 1 (by decide)) id
  exact h.trans h0.symm

lemma auxiliaryF_zero (B : Fin 7 → Basis) (a : Charge) :
    auxiliaryF B 0 a = elementaryAuxiliary B 0 a := by simp [auxiliaryF]

lemma auxiliaryF_one (B : Fin 7 → Basis) (a : Charge) :
    auxiliaryF B 1 a = fun ω => (((5 : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ s : Fin 5, elementaryAuxiliary B s.succ a ω := by
  simp [auxiliaryF]

/-- The `(0,0)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_zero_zero (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 0 a) (auxiliaryF B 0 v) =
      mixedMoment B (gramCharges a v) (gramLabels 0 0) := by
  rw [auxiliaryF_zero, auxiliaryF_zero, elementaryAuxiliary_gram B hB]

/-- The `(0,1)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_zero_one (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 0 a) (auxiliaryF B 1 v) =
      mixedMoment B (gramCharges a v) (gramLabels 0 1) := by
  rw [auxiliaryF_zero, auxiliaryF_one, realGram_smul_right, realGram_sum_right]
  simp_rw [elementaryAuxiliary_gram B hB, gramMoment_zero_succ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The `(1,0)` case of the manuscript Gram formula. -/
theorem auxiliaryGram_one_zero (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 1 a) (auxiliaryF B 0 v) =
      mixedMoment B (gramCharges a v) (gramLabels 1 0) := by
  rw [auxiliaryF_one, auxiliaryF_zero, realGram_smul_left, realGram_sum_left]
  simp_rw [elementaryAuxiliary_gram B hB, gramMoment_succ_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma five_by_five_same_different (A C : ℝ) :
    (∑ s : Fin 5, ∑ t : Fin 5, if s = t then A else C) = 5 * A + 20 * C := by
  have h (s t : Fin 5) : (if s = t then A else C) = (if s = t then A - C else 0) + C := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp
  ring

/-- Five diagonal and twenty off-diagonal choices produce the exact `1/5`
and `4/5` coefficients in the `(1,1)` Gram entry. -/
theorem auxiliaryGram_one_one (B : Fin 7 → Basis) (hB : IsMUBFamily B) (a v : Charge) :
    realGram (auxiliaryF B 1 a) (auxiliaryF B 1 v) =
      (1 / 5 : ℝ) * mixedMoment B (gramCharges a v) (gramLabels 1 1) +
      (4 / 5 : ℝ) * mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
  rw [auxiliaryF_one, auxiliaryF_one, realGram_smul_left, realGram_smul_right,
    realGram_sum_left]
  simp_rw [realGram_sum_right, elementaryAuxiliary_gram B hB]
  have h (s t : Fin 5) : mixedMoment B (gramCharges a v) (gramLabels s.succ t.succ) =
      if s = t then mixedMoment B (gramCharges a v) (gramLabels 1 1)
      else mixedMoment B (gramCharges a v) (gramLabels 1 2) := by
    by_cases hst : s = t
    · subst t
      rw [ite_eq_left rfl]
      exact gramMoment_succ_self B a v s
    · rw [ite_eq_right hst]
      exact gramMoment_succ_distinct B a v s t hst
  simp_rw [h]
  rw [five_by_five_same_different]
  ring

/-- A uniform statement of all three entries other than `(1,1)`. -/
theorem auxiliaryGram_other (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (hst : ¬ (s = 1 ∧ t = 1)) (a v : Charge) :
    realGram (auxiliaryF B s a) (auxiliaryF B t v) =
      mixedMoment B (gramCharges a v)
        (gramLabels (Fin.castLE (by decide : 2 ≤ 6) s) (Fin.castLE (by decide : 2 ≤ 6) t)) := by
  fin_cases s <;> fin_cases t
  · exact auxiliaryGram_zero_zero B hB a v
  · exact auxiliaryGram_zero_one B hB a v
  · exact auxiliaryGram_one_zero B hB a v
  · exact (hst ⟨rfl, rfl⟩).elim

theorem auxiliaryGram_eq (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    realGram (auxiliaryF B s a) (auxiliaryF B t v) =
      auxiliaryMixedEntry B s t a v := by
  unfold auxiliaryMixedEntry
  split_ifs with hst
  · rcases hst with ⟨rfl, rfl⟩
    exact auxiliaryGram_one_one B hB a v
  · exact auxiliaryGram_other B hB s t hst a v

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_AuxiliaryInterpretation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Interpreting the certificate's expanded auxiliary functions

The integer tagged terms are ordinary finite linear combinations of the
manuscript's two auxiliary functions. Their real Gram products expand into
the exact mixed-moment expressions used by the certificate. Positive
semidefiniteness of a coefficient matrix proves nonnegativity independently
of how its entries or its finite lists of terms were obtained.
-/

noncomputable section
open scoped BigOperators

namespace MUB6.Certificate.GramFunctions

theorem LinearForm.auxiliaryEval_gram (P Q : LinearForm) (B : Fin 7 → Basis)
    (hB : IsMUBFamily B) :
    realGram (P.auxiliaryEval B) (Q.auxiliaryEval B) = P.mixedGram Q B := by
  unfold LinearForm.auxiliaryEval LinearForm.eval LinearForm.mixedGram
  have hcast (z : ℤ) : (z : ℂ) = ((z : ℝ) : ℂ) := by norm_cast
  simp_rw [hcast]
  rw [realGram_weighted_sum]
  simp_rw [auxiliaryGram_eq B hB]

end MUB6.Certificate.GramFunctions

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_CompareMerge
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_reindex _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Sparse collection needs only a computable comparison, not order axioms.
The comparison changes the representation but never its real evaluation. -/
namespace MUB6.Certificate.Integer.Sparse

variable {ι : Type*} [DecidableEq ι]

theorem eval_mergeByFuel (less : ι → ι → Bool) (fuel : ℕ)
    (a b : Sparse ι) (x : ι → ℝ) :
    eval (mergeByFuel less fuel a b) x = eval a x + eval b x := by
  induction fuel generalizing a b with
  | zero => simp [mergeByFuel]
  | succ fuel ih =>
    cases a with
    | nil => simp [mergeByFuel]
    | cons a as =>
      cases b with
      | nil => simp [mergeByFuel]
      | cons b bs =>
        simp only [mergeByFuel]
        split_ifs with hlt heq hz
        · simp only [eval_cons, ih]
          ring
        · simp only [ih, eval_cons]
          have hc : (a.2 : ℝ) + (b.2 : ℝ) = 0 := by exact_mod_cast hz
          have hcx := congrArg (fun z : ℝ => z * x b.1) hc
          simp only [add_mul, zero_mul] at hcx
          rw [heq]
          linarith
        · simp only [eval_cons, ih, Int.cast_add]
          rw [heq]
          ring
        · simp only [eval_cons, ih]
          ring

@[simp] theorem eval_mergeBy (less : ι → ι → Bool) (a b : Sparse ι) (x : ι → ℝ) :
    eval (mergeBy less a b) x = eval a x + eval b x := eval_mergeByFuel _ _ _ _ _

omit [DecidableEq ι] in
theorem eval_flatten (vs : List (Sparse ι)) (x : ι → ℝ) :
    eval vs.flatten x = (vs.map (fun v => eval v x)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem eval_mergePairs (less : ι → ι → Bool) (vs : List (Sparse ι)) (x : ι → ℝ) :
    ((mergePairs less vs).map (fun v => eval v x)).sum =
      (vs.map (fun v => eval v x)).sum := by
  induction vs using mergePairs.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b rest ih => simp [mergePairs, ih, add_assoc]

theorem eval_collectLevels (less : ι → ι → Bool) (fuel : ℕ)
    (vs : List (Sparse ι)) (x : ι → ℝ) :
    eval (collectLevels less fuel vs) x = (vs.map (fun v => eval v x)).sum := by
  induction fuel generalizing vs with
  | zero => exact eval_flatten vs x
  | succ fuel ih =>
    cases vs with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil => simp [collectLevels]
      | cons b rest =>
        rw [collectLevels, ih, eval_mergePairs]

@[simp] theorem eval_collectBalanced (less : ι → ι → Bool) (v : Sparse ι) (x : ι → ℝ) :
    eval (collectBalanced less v) x = eval v x := by
  rw [collectBalanced, eval_collectLevels]
  simp [eval, Function.comp_def]

end MUB6.Certificate.Integer.Sparse

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_GramNormalization
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Row permutation and symmetry normalization of auxiliary Gram terms.
The normalizer is executable, but its interpretation theorem is an ordinary
proof valid for arbitrary complex mutually unbiased bases. -/

open scoped BigOperators

namespace MUB6.GramNormalization

theorem orderedKey_leftCharge (s t : Fin 2) (a v : Charge) :
    (orderedKey s t a v).leftCharge = a ∘ rowPermutation a v := by
  funext i
  have hi : i.val < (rowOrder a v).length := by rw [rowOrder_length]; exact i.isLt
  simp [Key.leftCharge, orderedKey, List.getD_eq_getElem?_getD, hi,
    rowPermutation, Equiv.ofBijective, rowAt]

theorem orderedKey_rightCharge (s t : Fin 2) (a v : Charge) :
    (orderedKey s t a v).rightCharge = v ∘ rowPermutation a v := by
  funext i
  have hi : i.val < (rowOrder a v).length := by rw [rowOrder_length]; exact i.isLt
  simp [Key.rightCharge, orderedKey, List.getD_eq_getElem?_getD, hi,
    rowPermutation, Equiv.ofBijective, rowAt]

theorem auxiliaryMixedEntry_row_permutation (B : Fin 7 → Basis)
    (s t : Fin 2) (a v : Charge) (π : Equiv.Perm Coord) :
    auxiliaryMixedEntry B s t (a ∘ π) (v ∘ π) = auxiliaryMixedEntry B s t a v := by
  have h : gramCharges (a ∘ π) (v ∘ π) = fun i j => gramCharges a v (π i) j := rfl
  simp only [auxiliaryMixedEntry, h, mixedMoment_row_permutation]

theorem auxiliaryMixedEntry_symm (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    auxiliaryMixedEntry B s t a v = auxiliaryMixedEntry B t s v a := by
  rw [← auxiliaryGram_eq B hB, ← auxiliaryGram_eq B hB, realGram_symm]

theorem eval_orderedKey (B : Fin 7 → Basis) (s t : Fin 2) (a v : Charge) :
    eval B (orderedKey s t a v) = auxiliaryMixedEntry B s t a v := by
  unfold eval
  rw [orderedKey_leftCharge, orderedKey_rightCharge]
  exact auxiliaryMixedEntry_row_permutation B s t a v (rowPermutation a v)

theorem eval_normalize (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (s t : Fin 2) (a v : Charge) :
    eval B (normalize s t a v) = auxiliaryMixedEntry B s t a v := by
  unfold normalize
  split <;> rw [eval_orderedKey]
  exact auxiliaryMixedEntry_symm B hB t s v a

end MUB6.GramNormalization

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_GramPolynomial
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_reindex _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite auxiliary Gram products interpreted as sparse normalized keys. -/
namespace MUB6.Certificate.GramPolynomial

open GramFunctions GramNormalization
open scoped BigOperators

theorem normalizedRow_eval (s : Fin 2) (a : Charge) (Q : LinearForm)
    (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (normalizedRow s a Q) (GramNormalization.eval B) =
      ∑ j, ((Q.terms j).coefficient : ℝ) *
        auxiliaryMixedEntry B s (Q.terms j).tag a (Q.terms j).charge := by
  simp [normalizedRow, Integer.Sparse.eval, List.map_ofFn, List.sum_ofFn,
    GramNormalization.eval_normalize B hB]

theorem mixedGram_eq_rows (P Q : LinearForm) (B : Fin 7 → Basis)
    (hB : IsMUBFamily B) :
    P.mixedGram Q B = ∑ i, ((P.terms i).coefficient : ℝ) *
      Integer.Sparse.eval (normalizedRow (P.terms i).tag (P.terms i).charge Q)
        (GramNormalization.eval B) := by
  simp_rw [normalizedRow_eval _ _ _ B hB, Finset.mul_sum]
  unfold LinearForm.mixedGram
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mixedGram_symm (P Q : LinearForm) (B : Fin 7 → Basis)
    (hB : IsMUBFamily B) : P.mixedGram Q B = Q.mixedGram P B := by
  rw [← LinearForm.auxiliaryEval_gram P Q B hB,
    ← LinearForm.auxiliaryEval_gram Q P B hB, realGram_symm]

theorem collectWeightedRows_eval {n : ℕ} (rows : Fin n → Integer.Sparse Key)
    (weights : Fin n → ℤ) (x : Key → ℝ) :
    Integer.Sparse.eval
      (Integer.Sparse.collectLevels keyLess n
        (List.ofFn fun i => Integer.Sparse.scale (weights i) (rows i))) x =
      ∑ i, (weights i : ℝ) * Integer.Sparse.eval (rows i) x := by
  rw [Integer.Sparse.eval_collectLevels]
  simp [List.map_ofFn, List.sum_ofFn]

end MUB6.Certificate.GramPolynomial

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Data
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

open scoped BigOperators

theorem weights_cast_0 (j : Fin 11) :
    (weights 0 j : ℚ) = GramData.Block2.Z 0 j := by
  revert j
  decide +kernel

theorem weights_cast_1 (j : Fin 11) :
    (weights 1 j : ℚ) = GramData.Block2.Z 1 j := by
  revert j
  decide +kernel

theorem weights_cast_2 (j : Fin 11) :
    (weights 2 j : ℚ) = GramData.Block2.Z 2 j := by
  revert j
  decide +kernel

theorem weights_cast_3 (j : Fin 11) :
    (weights 3 j : ℚ) = GramData.Block2.Z 3 j := by
  revert j
  decide +kernel

theorem weights_cast_4 (j : Fin 11) :
    (weights 4 j : ℚ) = GramData.Block2.Z 4 j := by
  revert j
  decide +kernel

theorem weights_cast_5 (j : Fin 11) :
    (weights 5 j : ℚ) = GramData.Block2.Z 5 j := by
  revert j
  decide +kernel

theorem weights_cast_6 (j : Fin 11) :
    (weights 6 j : ℚ) = GramData.Block2.Z 6 j := by
  revert j
  decide +kernel

theorem weights_cast_7 (j : Fin 11) :
    (weights 7 j : ℚ) = GramData.Block2.Z 7 j := by
  revert j
  decide +kernel

theorem weights_cast_8 (j : Fin 11) :
    (weights 8 j : ℚ) = GramData.Block2.Z 8 j := by
  revert j
  decide +kernel

theorem weights_cast_9 (j : Fin 11) :
    (weights 9 j : ℚ) = GramData.Block2.Z 9 j := by
  revert j
  decide +kernel

theorem weights_cast_10 (j : Fin 11) :
    (weights 10 j : ℚ) = GramData.Block2.Z 10 j := by
  revert j
  decide +kernel

theorem weights_cast (i j : Fin 11) :
    (weights i j : ℚ) = GramData.Block2.Z i j := by
  fin_cases i
  · exact weights_cast_0 j
  · exact weights_cast_1 j
  · exact weights_cast_2 j
  · exact weights_cast_3 j
  · exact weights_cast_4 j
  · exact weights_cast_5 j
  · exact weights_cast_6 j
  · exact weights_cast_7 j
  · exact weights_cast_8 j
  · exact weights_cast_9 j
  · exact weights_cast_10 j

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_0_0 :
    Integer.Sparse.reindex key entry_0_0 = GramEntries.Block2.entries 0 0 := by
  decide +kernel

theorem entry_reindex_0_1 :
    Integer.Sparse.reindex key entry_0_1 = GramEntries.Block2.entries 0 1 := by
  decide +kernel

theorem entry_reindex_0_2 :
    Integer.Sparse.reindex key entry_0_2 = GramEntries.Block2.entries 0 2 := by
  decide +kernel

theorem entry_reindex_0_3 :
    Integer.Sparse.reindex key entry_0_3 = GramEntries.Block2.entries 0 3 := by
  decide +kernel

theorem entry_reindex_0_4 :
    Integer.Sparse.reindex key entry_0_4 = GramEntries.Block2.entries 0 4 := by
  decide +kernel

theorem entry_reindex_0_5 :
    Integer.Sparse.reindex key entry_0_5 = GramEntries.Block2.entries 0 5 := by
  decide +kernel

theorem entry_reindex_0_6 :
    Integer.Sparse.reindex key entry_0_6 = GramEntries.Block2.entries 0 6 := by
  decide +kernel

theorem entry_reindex_0_7 :
    Integer.Sparse.reindex key entry_0_7 = GramEntries.Block2.entries 0 7 := by
  decide +kernel

theorem entry_reindex_0_8 :
    Integer.Sparse.reindex key entry_0_8 = GramEntries.Block2.entries 0 8 := by
  decide +kernel

theorem entry_reindex_0_9 :
    Integer.Sparse.reindex key entry_0_9 = GramEntries.Block2.entries 0 9 := by
  decide +kernel

theorem entry_reindex_0_10 :
    Integer.Sparse.reindex key entry_0_10 = GramEntries.Block2.entries 0 10 := by
  decide +kernel

theorem entries_reindex_0 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 0 j) = GramEntries.Block2.entries 0 j := by
  fin_cases j
  · exact entry_reindex_0_0
  · exact entry_reindex_0_1
  · exact entry_reindex_0_2
  · exact entry_reindex_0_3
  · exact entry_reindex_0_4
  · exact entry_reindex_0_5
  · exact entry_reindex_0_6
  · exact entry_reindex_0_7
  · exact entry_reindex_0_8
  · exact entry_reindex_0_9
  · exact entry_reindex_0_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_1_0 :
    Integer.Sparse.reindex key entry_1_0 = GramEntries.Block2.entries 1 0 := by
  decide +kernel

theorem entry_reindex_1_1 :
    Integer.Sparse.reindex key entry_1_1 = GramEntries.Block2.entries 1 1 := by
  decide +kernel

theorem entry_reindex_1_2 :
    Integer.Sparse.reindex key entry_1_2 = GramEntries.Block2.entries 1 2 := by
  decide +kernel

theorem entry_reindex_1_3 :
    Integer.Sparse.reindex key entry_1_3 = GramEntries.Block2.entries 1 3 := by
  decide +kernel

theorem entry_reindex_1_4 :
    Integer.Sparse.reindex key entry_1_4 = GramEntries.Block2.entries 1 4 := by
  decide +kernel

theorem entry_reindex_1_5 :
    Integer.Sparse.reindex key entry_1_5 = GramEntries.Block2.entries 1 5 := by
  decide +kernel

theorem entry_reindex_1_6 :
    Integer.Sparse.reindex key entry_1_6 = GramEntries.Block2.entries 1 6 := by
  decide +kernel

theorem entry_reindex_1_7 :
    Integer.Sparse.reindex key entry_1_7 = GramEntries.Block2.entries 1 7 := by
  decide +kernel

theorem entry_reindex_1_8 :
    Integer.Sparse.reindex key entry_1_8 = GramEntries.Block2.entries 1 8 := by
  decide +kernel

theorem entry_reindex_1_9 :
    Integer.Sparse.reindex key entry_1_9 = GramEntries.Block2.entries 1 9 := by
  decide +kernel

theorem entry_reindex_1_10 :
    Integer.Sparse.reindex key entry_1_10 = GramEntries.Block2.entries 1 10 := by
  decide +kernel

theorem entries_reindex_1 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 1 j) = GramEntries.Block2.entries 1 j := by
  fin_cases j
  · exact entry_reindex_1_0
  · exact entry_reindex_1_1
  · exact entry_reindex_1_2
  · exact entry_reindex_1_3
  · exact entry_reindex_1_4
  · exact entry_reindex_1_5
  · exact entry_reindex_1_6
  · exact entry_reindex_1_7
  · exact entry_reindex_1_8
  · exact entry_reindex_1_9
  · exact entry_reindex_1_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_10_0 :
    Integer.Sparse.reindex key entry_10_0 = GramEntries.Block2.entries 10 0 := by
  decide +kernel

theorem entry_reindex_10_1 :
    Integer.Sparse.reindex key entry_10_1 = GramEntries.Block2.entries 10 1 := by
  decide +kernel

theorem entry_reindex_10_2 :
    Integer.Sparse.reindex key entry_10_2 = GramEntries.Block2.entries 10 2 := by
  decide +kernel

theorem entry_reindex_10_3 :
    Integer.Sparse.reindex key entry_10_3 = GramEntries.Block2.entries 10 3 := by
  decide +kernel

theorem entry_reindex_10_4 :
    Integer.Sparse.reindex key entry_10_4 = GramEntries.Block2.entries 10 4 := by
  decide +kernel

theorem entry_reindex_10_5 :
    Integer.Sparse.reindex key entry_10_5 = GramEntries.Block2.entries 10 5 := by
  decide +kernel

theorem entry_reindex_10_6 :
    Integer.Sparse.reindex key entry_10_6 = GramEntries.Block2.entries 10 6 := by
  decide +kernel

theorem entry_reindex_10_7 :
    Integer.Sparse.reindex key entry_10_7 = GramEntries.Block2.entries 10 7 := by
  decide +kernel

theorem entry_reindex_10_8 :
    Integer.Sparse.reindex key entry_10_8 = GramEntries.Block2.entries 10 8 := by
  decide +kernel

theorem entry_reindex_10_9 :
    Integer.Sparse.reindex key entry_10_9 = GramEntries.Block2.entries 10 9 := by
  decide +kernel

theorem entry_reindex_10_10 :
    Integer.Sparse.reindex key entry_10_10 = GramEntries.Block2.entries 10 10 := by
  decide +kernel

theorem entries_reindex_10 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 10 j) = GramEntries.Block2.entries 10 j := by
  fin_cases j
  · exact entry_reindex_10_0
  · exact entry_reindex_10_1
  · exact entry_reindex_10_2
  · exact entry_reindex_10_3
  · exact entry_reindex_10_4
  · exact entry_reindex_10_5
  · exact entry_reindex_10_6
  · exact entry_reindex_10_7
  · exact entry_reindex_10_8
  · exact entry_reindex_10_9
  · exact entry_reindex_10_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_2_0 :
    Integer.Sparse.reindex key entry_2_0 = GramEntries.Block2.entries 2 0 := by
  decide +kernel

theorem entry_reindex_2_1 :
    Integer.Sparse.reindex key entry_2_1 = GramEntries.Block2.entries 2 1 := by
  decide +kernel

theorem entry_reindex_2_2 :
    Integer.Sparse.reindex key entry_2_2 = GramEntries.Block2.entries 2 2 := by
  decide +kernel

theorem entry_reindex_2_3 :
    Integer.Sparse.reindex key entry_2_3 = GramEntries.Block2.entries 2 3 := by
  decide +kernel

theorem entry_reindex_2_4 :
    Integer.Sparse.reindex key entry_2_4 = GramEntries.Block2.entries 2 4 := by
  decide +kernel

theorem entry_reindex_2_5 :
    Integer.Sparse.reindex key entry_2_5 = GramEntries.Block2.entries 2 5 := by
  decide +kernel

theorem entry_reindex_2_6 :
    Integer.Sparse.reindex key entry_2_6 = GramEntries.Block2.entries 2 6 := by
  decide +kernel

theorem entry_reindex_2_7 :
    Integer.Sparse.reindex key entry_2_7 = GramEntries.Block2.entries 2 7 := by
  decide +kernel

theorem entry_reindex_2_8 :
    Integer.Sparse.reindex key entry_2_8 = GramEntries.Block2.entries 2 8 := by
  decide +kernel

theorem entry_reindex_2_9 :
    Integer.Sparse.reindex key entry_2_9 = GramEntries.Block2.entries 2 9 := by
  decide +kernel

theorem entry_reindex_2_10 :
    Integer.Sparse.reindex key entry_2_10 = GramEntries.Block2.entries 2 10 := by
  decide +kernel

theorem entries_reindex_2 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 2 j) = GramEntries.Block2.entries 2 j := by
  fin_cases j
  · exact entry_reindex_2_0
  · exact entry_reindex_2_1
  · exact entry_reindex_2_2
  · exact entry_reindex_2_3
  · exact entry_reindex_2_4
  · exact entry_reindex_2_5
  · exact entry_reindex_2_6
  · exact entry_reindex_2_7
  · exact entry_reindex_2_8
  · exact entry_reindex_2_9
  · exact entry_reindex_2_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_3_0 :
    Integer.Sparse.reindex key entry_3_0 = GramEntries.Block2.entries 3 0 := by
  decide +kernel

theorem entry_reindex_3_1 :
    Integer.Sparse.reindex key entry_3_1 = GramEntries.Block2.entries 3 1 := by
  decide +kernel

theorem entry_reindex_3_2 :
    Integer.Sparse.reindex key entry_3_2 = GramEntries.Block2.entries 3 2 := by
  decide +kernel

theorem entry_reindex_3_3 :
    Integer.Sparse.reindex key entry_3_3 = GramEntries.Block2.entries 3 3 := by
  decide +kernel

theorem entry_reindex_3_4 :
    Integer.Sparse.reindex key entry_3_4 = GramEntries.Block2.entries 3 4 := by
  decide +kernel

theorem entry_reindex_3_5 :
    Integer.Sparse.reindex key entry_3_5 = GramEntries.Block2.entries 3 5 := by
  decide +kernel

theorem entry_reindex_3_6 :
    Integer.Sparse.reindex key entry_3_6 = GramEntries.Block2.entries 3 6 := by
  decide +kernel

theorem entry_reindex_3_7 :
    Integer.Sparse.reindex key entry_3_7 = GramEntries.Block2.entries 3 7 := by
  decide +kernel

theorem entry_reindex_3_8 :
    Integer.Sparse.reindex key entry_3_8 = GramEntries.Block2.entries 3 8 := by
  decide +kernel

theorem entry_reindex_3_9 :
    Integer.Sparse.reindex key entry_3_9 = GramEntries.Block2.entries 3 9 := by
  decide +kernel

theorem entry_reindex_3_10 :
    Integer.Sparse.reindex key entry_3_10 = GramEntries.Block2.entries 3 10 := by
  decide +kernel

theorem entries_reindex_3 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 3 j) = GramEntries.Block2.entries 3 j := by
  fin_cases j
  · exact entry_reindex_3_0
  · exact entry_reindex_3_1
  · exact entry_reindex_3_2
  · exact entry_reindex_3_3
  · exact entry_reindex_3_4
  · exact entry_reindex_3_5
  · exact entry_reindex_3_6
  · exact entry_reindex_3_7
  · exact entry_reindex_3_8
  · exact entry_reindex_3_9
  · exact entry_reindex_3_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex4
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_4_0 :
    Integer.Sparse.reindex key entry_4_0 = GramEntries.Block2.entries 4 0 := by
  decide +kernel

theorem entry_reindex_4_1 :
    Integer.Sparse.reindex key entry_4_1 = GramEntries.Block2.entries 4 1 := by
  decide +kernel

theorem entry_reindex_4_2 :
    Integer.Sparse.reindex key entry_4_2 = GramEntries.Block2.entries 4 2 := by
  decide +kernel

theorem entry_reindex_4_3 :
    Integer.Sparse.reindex key entry_4_3 = GramEntries.Block2.entries 4 3 := by
  decide +kernel

theorem entry_reindex_4_4 :
    Integer.Sparse.reindex key entry_4_4 = GramEntries.Block2.entries 4 4 := by
  decide +kernel

theorem entry_reindex_4_5 :
    Integer.Sparse.reindex key entry_4_5 = GramEntries.Block2.entries 4 5 := by
  decide +kernel

theorem entry_reindex_4_6 :
    Integer.Sparse.reindex key entry_4_6 = GramEntries.Block2.entries 4 6 := by
  decide +kernel

theorem entry_reindex_4_7 :
    Integer.Sparse.reindex key entry_4_7 = GramEntries.Block2.entries 4 7 := by
  decide +kernel

theorem entry_reindex_4_8 :
    Integer.Sparse.reindex key entry_4_8 = GramEntries.Block2.entries 4 8 := by
  decide +kernel

theorem entry_reindex_4_9 :
    Integer.Sparse.reindex key entry_4_9 = GramEntries.Block2.entries 4 9 := by
  decide +kernel

theorem entry_reindex_4_10 :
    Integer.Sparse.reindex key entry_4_10 = GramEntries.Block2.entries 4 10 := by
  decide +kernel

theorem entries_reindex_4 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 4 j) = GramEntries.Block2.entries 4 j := by
  fin_cases j
  · exact entry_reindex_4_0
  · exact entry_reindex_4_1
  · exact entry_reindex_4_2
  · exact entry_reindex_4_3
  · exact entry_reindex_4_4
  · exact entry_reindex_4_5
  · exact entry_reindex_4_6
  · exact entry_reindex_4_7
  · exact entry_reindex_4_8
  · exact entry_reindex_4_9
  · exact entry_reindex_4_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_5_0 :
    Integer.Sparse.reindex key entry_5_0 = GramEntries.Block2.entries 5 0 := by
  decide +kernel

theorem entry_reindex_5_1 :
    Integer.Sparse.reindex key entry_5_1 = GramEntries.Block2.entries 5 1 := by
  decide +kernel

theorem entry_reindex_5_2 :
    Integer.Sparse.reindex key entry_5_2 = GramEntries.Block2.entries 5 2 := by
  decide +kernel

theorem entry_reindex_5_3 :
    Integer.Sparse.reindex key entry_5_3 = GramEntries.Block2.entries 5 3 := by
  decide +kernel

theorem entry_reindex_5_4 :
    Integer.Sparse.reindex key entry_5_4 = GramEntries.Block2.entries 5 4 := by
  decide +kernel

theorem entry_reindex_5_5 :
    Integer.Sparse.reindex key entry_5_5 = GramEntries.Block2.entries 5 5 := by
  decide +kernel

theorem entry_reindex_5_6 :
    Integer.Sparse.reindex key entry_5_6 = GramEntries.Block2.entries 5 6 := by
  decide +kernel

theorem entry_reindex_5_7 :
    Integer.Sparse.reindex key entry_5_7 = GramEntries.Block2.entries 5 7 := by
  decide +kernel

theorem entry_reindex_5_8 :
    Integer.Sparse.reindex key entry_5_8 = GramEntries.Block2.entries 5 8 := by
  decide +kernel

theorem entry_reindex_5_9 :
    Integer.Sparse.reindex key entry_5_9 = GramEntries.Block2.entries 5 9 := by
  decide +kernel

theorem entry_reindex_5_10 :
    Integer.Sparse.reindex key entry_5_10 = GramEntries.Block2.entries 5 10 := by
  decide +kernel

theorem entries_reindex_5 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 5 j) = GramEntries.Block2.entries 5 j := by
  fin_cases j
  · exact entry_reindex_5_0
  · exact entry_reindex_5_1
  · exact entry_reindex_5_2
  · exact entry_reindex_5_3
  · exact entry_reindex_5_4
  · exact entry_reindex_5_5
  · exact entry_reindex_5_6
  · exact entry_reindex_5_7
  · exact entry_reindex_5_8
  · exact entry_reindex_5_9
  · exact entry_reindex_5_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_6_0 :
    Integer.Sparse.reindex key entry_6_0 = GramEntries.Block2.entries 6 0 := by
  decide +kernel

theorem entry_reindex_6_1 :
    Integer.Sparse.reindex key entry_6_1 = GramEntries.Block2.entries 6 1 := by
  decide +kernel

theorem entry_reindex_6_2 :
    Integer.Sparse.reindex key entry_6_2 = GramEntries.Block2.entries 6 2 := by
  decide +kernel

theorem entry_reindex_6_3 :
    Integer.Sparse.reindex key entry_6_3 = GramEntries.Block2.entries 6 3 := by
  decide +kernel

theorem entry_reindex_6_4 :
    Integer.Sparse.reindex key entry_6_4 = GramEntries.Block2.entries 6 4 := by
  decide +kernel

theorem entry_reindex_6_5 :
    Integer.Sparse.reindex key entry_6_5 = GramEntries.Block2.entries 6 5 := by
  decide +kernel

theorem entry_reindex_6_6 :
    Integer.Sparse.reindex key entry_6_6 = GramEntries.Block2.entries 6 6 := by
  decide +kernel

theorem entry_reindex_6_7 :
    Integer.Sparse.reindex key entry_6_7 = GramEntries.Block2.entries 6 7 := by
  decide +kernel

theorem entry_reindex_6_8 :
    Integer.Sparse.reindex key entry_6_8 = GramEntries.Block2.entries 6 8 := by
  decide +kernel

theorem entry_reindex_6_9 :
    Integer.Sparse.reindex key entry_6_9 = GramEntries.Block2.entries 6 9 := by
  decide +kernel

theorem entry_reindex_6_10 :
    Integer.Sparse.reindex key entry_6_10 = GramEntries.Block2.entries 6 10 := by
  decide +kernel

theorem entries_reindex_6 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 6 j) = GramEntries.Block2.entries 6 j := by
  fin_cases j
  · exact entry_reindex_6_0
  · exact entry_reindex_6_1
  · exact entry_reindex_6_2
  · exact entry_reindex_6_3
  · exact entry_reindex_6_4
  · exact entry_reindex_6_5
  · exact entry_reindex_6_6
  · exact entry_reindex_6_7
  · exact entry_reindex_6_8
  · exact entry_reindex_6_9
  · exact entry_reindex_6_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_7_0 :
    Integer.Sparse.reindex key entry_7_0 = GramEntries.Block2.entries 7 0 := by
  decide +kernel

theorem entry_reindex_7_1 :
    Integer.Sparse.reindex key entry_7_1 = GramEntries.Block2.entries 7 1 := by
  decide +kernel

theorem entry_reindex_7_2 :
    Integer.Sparse.reindex key entry_7_2 = GramEntries.Block2.entries 7 2 := by
  decide +kernel

theorem entry_reindex_7_3 :
    Integer.Sparse.reindex key entry_7_3 = GramEntries.Block2.entries 7 3 := by
  decide +kernel

theorem entry_reindex_7_4 :
    Integer.Sparse.reindex key entry_7_4 = GramEntries.Block2.entries 7 4 := by
  decide +kernel

theorem entry_reindex_7_5 :
    Integer.Sparse.reindex key entry_7_5 = GramEntries.Block2.entries 7 5 := by
  decide +kernel

theorem entry_reindex_7_6 :
    Integer.Sparse.reindex key entry_7_6 = GramEntries.Block2.entries 7 6 := by
  decide +kernel

theorem entry_reindex_7_7 :
    Integer.Sparse.reindex key entry_7_7 = GramEntries.Block2.entries 7 7 := by
  decide +kernel

theorem entry_reindex_7_8 :
    Integer.Sparse.reindex key entry_7_8 = GramEntries.Block2.entries 7 8 := by
  decide +kernel

theorem entry_reindex_7_9 :
    Integer.Sparse.reindex key entry_7_9 = GramEntries.Block2.entries 7 9 := by
  decide +kernel

theorem entry_reindex_7_10 :
    Integer.Sparse.reindex key entry_7_10 = GramEntries.Block2.entries 7 10 := by
  decide +kernel

theorem entries_reindex_7 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 7 j) = GramEntries.Block2.entries 7 j := by
  fin_cases j
  · exact entry_reindex_7_0
  · exact entry_reindex_7_1
  · exact entry_reindex_7_2
  · exact entry_reindex_7_3
  · exact entry_reindex_7_4
  · exact entry_reindex_7_5
  · exact entry_reindex_7_6
  · exact entry_reindex_7_7
  · exact entry_reindex_7_8
  · exact entry_reindex_7_9
  · exact entry_reindex_7_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_8_0 :
    Integer.Sparse.reindex key entry_8_0 = GramEntries.Block2.entries 8 0 := by
  decide +kernel

theorem entry_reindex_8_1 :
    Integer.Sparse.reindex key entry_8_1 = GramEntries.Block2.entries 8 1 := by
  decide +kernel

theorem entry_reindex_8_2 :
    Integer.Sparse.reindex key entry_8_2 = GramEntries.Block2.entries 8 2 := by
  decide +kernel

theorem entry_reindex_8_3 :
    Integer.Sparse.reindex key entry_8_3 = GramEntries.Block2.entries 8 3 := by
  decide +kernel

theorem entry_reindex_8_4 :
    Integer.Sparse.reindex key entry_8_4 = GramEntries.Block2.entries 8 4 := by
  decide +kernel

theorem entry_reindex_8_5 :
    Integer.Sparse.reindex key entry_8_5 = GramEntries.Block2.entries 8 5 := by
  decide +kernel

theorem entry_reindex_8_6 :
    Integer.Sparse.reindex key entry_8_6 = GramEntries.Block2.entries 8 6 := by
  decide +kernel

theorem entry_reindex_8_7 :
    Integer.Sparse.reindex key entry_8_7 = GramEntries.Block2.entries 8 7 := by
  decide +kernel

theorem entry_reindex_8_8 :
    Integer.Sparse.reindex key entry_8_8 = GramEntries.Block2.entries 8 8 := by
  decide +kernel

theorem entry_reindex_8_9 :
    Integer.Sparse.reindex key entry_8_9 = GramEntries.Block2.entries 8 9 := by
  decide +kernel

theorem entry_reindex_8_10 :
    Integer.Sparse.reindex key entry_8_10 = GramEntries.Block2.entries 8 10 := by
  decide +kernel

theorem entries_reindex_8 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 8 j) = GramEntries.Block2.entries 8 j := by
  fin_cases j
  · exact entry_reindex_8_0
  · exact entry_reindex_8_1
  · exact entry_reindex_8_2
  · exact entry_reindex_8_3
  · exact entry_reindex_8_4
  · exact entry_reindex_8_5
  · exact entry_reindex_8_6
  · exact entry_reindex_8_7
  · exact entry_reindex_8_8
  · exact entry_reindex_8_9
  · exact entry_reindex_8_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entry_reindex_9_0 :
    Integer.Sparse.reindex key entry_9_0 = GramEntries.Block2.entries 9 0 := by
  decide +kernel

theorem entry_reindex_9_1 :
    Integer.Sparse.reindex key entry_9_1 = GramEntries.Block2.entries 9 1 := by
  decide +kernel

theorem entry_reindex_9_2 :
    Integer.Sparse.reindex key entry_9_2 = GramEntries.Block2.entries 9 2 := by
  decide +kernel

theorem entry_reindex_9_3 :
    Integer.Sparse.reindex key entry_9_3 = GramEntries.Block2.entries 9 3 := by
  decide +kernel

theorem entry_reindex_9_4 :
    Integer.Sparse.reindex key entry_9_4 = GramEntries.Block2.entries 9 4 := by
  decide +kernel

theorem entry_reindex_9_5 :
    Integer.Sparse.reindex key entry_9_5 = GramEntries.Block2.entries 9 5 := by
  decide +kernel

theorem entry_reindex_9_6 :
    Integer.Sparse.reindex key entry_9_6 = GramEntries.Block2.entries 9 6 := by
  decide +kernel

theorem entry_reindex_9_7 :
    Integer.Sparse.reindex key entry_9_7 = GramEntries.Block2.entries 9 7 := by
  decide +kernel

theorem entry_reindex_9_8 :
    Integer.Sparse.reindex key entry_9_8 = GramEntries.Block2.entries 9 8 := by
  decide +kernel

theorem entry_reindex_9_9 :
    Integer.Sparse.reindex key entry_9_9 = GramEntries.Block2.entries 9 9 := by
  decide +kernel

theorem entry_reindex_9_10 :
    Integer.Sparse.reindex key entry_9_10 = GramEntries.Block2.entries 9 10 := by
  decide +kernel

theorem entries_reindex_9 (j : Fin 11) :
    Integer.Sparse.reindex key (entries 9 j) = GramEntries.Block2.entries 9 j := by
  fin_cases j
  · exact entry_reindex_9_0
  · exact entry_reindex_9_1
  · exact entry_reindex_9_2
  · exact entry_reindex_9_3
  · exact entry_reindex_9_4
  · exact entry_reindex_9_5
  · exact entry_reindex_9_6
  · exact entry_reindex_9_7
  · exact entry_reindex_9_8
  · exact entry_reindex_9_9
  · exact entry_reindex_9_10

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Reindex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramAssembly.Block2

theorem entries_reindex (i j : Fin 11) :
    Integer.Sparse.reindex key (entries i j) = GramEntries.Block2.entries i j := by
  fin_cases i
  · exact entries_reindex_0 j
  · exact entries_reindex_1 j
  · exact entries_reindex_2 j
  · exact entries_reindex_3 j
  · exact entries_reindex_4 j
  · exact entries_reindex_5 j
  · exact entries_reindex_6 j
  · exact entries_reindex_7 j
  · exact entries_reindex_8 j
  · exact entries_reindex_9 j
  · exact entries_reindex_10 j

end MUB6.Certificate.GramAssembly.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramRows_Block69
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramRows

open GramNormalization

theorem rawRowCheck5858 : GramPolynomial.normalizedRow 1 ![1, -1, -2, 0, 1, 1] GramFunctions.Block2.form5 = rawRow5858 := by decide +kernel

theorem rowCheck5858 : row5858 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5858 := by decide +kernel

theorem rowEval5858 (x : Key → ℝ) : Integer.Sparse.eval row5858 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, -2, 0, 1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5858, Integer.Sparse.eval_collectBalanced, rawRowCheck5858]

theorem rawRowCheck5859 : GramPolynomial.normalizedRow 1 ![1, -1, -2, 1, 0, 1] GramFunctions.Block2.form5 = rawRow5859 := by decide +kernel

theorem rowCheck5859 : row5859 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5859 := by decide +kernel

theorem rowEval5859 (x : Key → ℝ) : Integer.Sparse.eval row5859 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, -2, 1, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5859, Integer.Sparse.eval_collectBalanced, rawRowCheck5859]

theorem rawRowCheck5860 : GramPolynomial.normalizedRow 1 ![1, -1, -2, 1, 1, 0] GramFunctions.Block2.form5 = rawRow5860 := by decide +kernel

theorem rowCheck5860 : row5860 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5860 := by decide +kernel

theorem rowEval5860 (x : Key → ℝ) : Integer.Sparse.eval row5860 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, -2, 1, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5860, Integer.Sparse.eval_collectBalanced, rawRowCheck5860]

theorem rawRowCheck5861 : GramPolynomial.normalizedRow 1 ![1, -1, 0, -2, 1, 1] GramFunctions.Block2.form5 = rawRow5861 := by decide +kernel

theorem rowCheck5861 : row5861 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5861 := by decide +kernel

theorem rowEval5861 (x : Key → ℝ) : Integer.Sparse.eval row5861 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 0, -2, 1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5861, Integer.Sparse.eval_collectBalanced, rawRowCheck5861]

theorem rawRowCheck5862 : GramPolynomial.normalizedRow 1 ![1, -1, 0, 1, -2, 1] GramFunctions.Block2.form5 = rawRow5862 := by decide +kernel

theorem rowCheck5862 : row5862 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5862 := by decide +kernel

theorem rowEval5862 (x : Key → ℝ) : Integer.Sparse.eval row5862 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 0, 1, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5862, Integer.Sparse.eval_collectBalanced, rawRowCheck5862]

theorem rawRowCheck5863 : GramPolynomial.normalizedRow 1 ![1, -1, 0, 1, 1, -2] GramFunctions.Block2.form5 = rawRow5863 := by decide +kernel

theorem rowCheck5863 : row5863 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5863 := by decide +kernel

theorem rowEval5863 (x : Key → ℝ) : Integer.Sparse.eval row5863 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 0, 1, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5863, Integer.Sparse.eval_collectBalanced, rawRowCheck5863]

theorem rawRowCheck5864 : GramPolynomial.normalizedRow 1 ![1, -1, 1, -2, 0, 1] GramFunctions.Block2.form5 = rawRow5864 := by decide +kernel

theorem rowCheck5864 : row5864 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5864 := by decide +kernel

theorem rowEval5864 (x : Key → ℝ) : Integer.Sparse.eval row5864 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, -2, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5864, Integer.Sparse.eval_collectBalanced, rawRowCheck5864]

theorem rawRowCheck5865 : GramPolynomial.normalizedRow 1 ![1, -1, 1, -2, 1, 0] GramFunctions.Block2.form5 = rawRow5865 := by decide +kernel

theorem rowCheck5865 : row5865 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5865 := by decide +kernel

theorem rowEval5865 (x : Key → ℝ) : Integer.Sparse.eval row5865 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, -2, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5865, Integer.Sparse.eval_collectBalanced, rawRowCheck5865]

theorem rawRowCheck5866 : GramPolynomial.normalizedRow 1 ![1, -1, 1, 0, -2, 1] GramFunctions.Block2.form5 = rawRow5866 := by decide +kernel

theorem rowCheck5866 : row5866 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5866 := by decide +kernel

theorem rowEval5866 (x : Key → ℝ) : Integer.Sparse.eval row5866 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, 0, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5866, Integer.Sparse.eval_collectBalanced, rawRowCheck5866]

theorem rawRowCheck5867 : GramPolynomial.normalizedRow 1 ![1, -1, 1, 0, 1, -2] GramFunctions.Block2.form5 = rawRow5867 := by decide +kernel

theorem rowCheck5867 : row5867 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5867 := by decide +kernel

theorem rowEval5867 (x : Key → ℝ) : Integer.Sparse.eval row5867 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, 0, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5867, Integer.Sparse.eval_collectBalanced, rawRowCheck5867]

theorem rawRowCheck5868 : GramPolynomial.normalizedRow 1 ![1, -1, 1, 1, -2, 0] GramFunctions.Block2.form5 = rawRow5868 := by decide +kernel

theorem rowCheck5868 : row5868 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5868 := by decide +kernel

theorem rowEval5868 (x : Key → ℝ) : Integer.Sparse.eval row5868 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, 1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5868, Integer.Sparse.eval_collectBalanced, rawRowCheck5868]

theorem rawRowCheck5869 : GramPolynomial.normalizedRow 1 ![1, -1, 1, 1, 0, -2] GramFunctions.Block2.form5 = rawRow5869 := by decide +kernel

theorem rowCheck5869 : row5869 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5869 := by decide +kernel

theorem rowEval5869 (x : Key → ℝ) : Integer.Sparse.eval row5869 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, -1, 1, 1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5869, Integer.Sparse.eval_collectBalanced, rawRowCheck5869]

theorem rawRowCheck5870 : GramPolynomial.normalizedRow 1 ![1, 0, -2, -1, 1, 1] GramFunctions.Block2.form5 = rawRow5870 := by decide +kernel

theorem rowCheck5870 : row5870 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5870 := by decide +kernel

theorem rowEval5870 (x : Key → ℝ) : Integer.Sparse.eval row5870 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -2, -1, 1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5870, Integer.Sparse.eval_collectBalanced, rawRowCheck5870]

theorem rawRowCheck5871 : GramPolynomial.normalizedRow 1 ![1, 0, -2, 1, -1, 1] GramFunctions.Block2.form5 = rawRow5871 := by decide +kernel

theorem rowCheck5871 : row5871 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5871 := by decide +kernel

theorem rowEval5871 (x : Key → ℝ) : Integer.Sparse.eval row5871 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -2, 1, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5871, Integer.Sparse.eval_collectBalanced, rawRowCheck5871]

theorem rawRowCheck5872 : GramPolynomial.normalizedRow 1 ![1, 0, -2, 1, 1, -1] GramFunctions.Block2.form5 = rawRow5872 := by decide +kernel

theorem rowCheck5872 : row5872 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5872 := by decide +kernel

theorem rowEval5872 (x : Key → ℝ) : Integer.Sparse.eval row5872 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -2, 1, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5872, Integer.Sparse.eval_collectBalanced, rawRowCheck5872]

theorem rawRowCheck5873 : GramPolynomial.normalizedRow 1 ![1, 0, -1, -2, 1, 1] GramFunctions.Block2.form5 = rawRow5873 := by decide +kernel

theorem rowCheck5873 : row5873 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5873 := by decide +kernel

theorem rowEval5873 (x : Key → ℝ) : Integer.Sparse.eval row5873 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -1, -2, 1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5873, Integer.Sparse.eval_collectBalanced, rawRowCheck5873]

theorem rawRowCheck5874 : GramPolynomial.normalizedRow 1 ![1, 0, -1, 1, -2, 1] GramFunctions.Block2.form5 = rawRow5874 := by decide +kernel

theorem rowCheck5874 : row5874 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5874 := by decide +kernel

theorem rowEval5874 (x : Key → ℝ) : Integer.Sparse.eval row5874 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -1, 1, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5874, Integer.Sparse.eval_collectBalanced, rawRowCheck5874]

theorem rawRowCheck5875 : GramPolynomial.normalizedRow 1 ![1, 0, -1, 1, 1, -2] GramFunctions.Block2.form5 = rawRow5875 := by decide +kernel

theorem rowCheck5875 : row5875 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5875 := by decide +kernel

theorem rowEval5875 (x : Key → ℝ) : Integer.Sparse.eval row5875 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, -1, 1, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5875, Integer.Sparse.eval_collectBalanced, rawRowCheck5875]

theorem rawRowCheck5876 : GramPolynomial.normalizedRow 1 ![1, 0, 1, -2, -1, 1] GramFunctions.Block2.form5 = rawRow5876 := by decide +kernel

theorem rowCheck5876 : row5876 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5876 := by decide +kernel

theorem rowEval5876 (x : Key → ℝ) : Integer.Sparse.eval row5876 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, -2, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5876, Integer.Sparse.eval_collectBalanced, rawRowCheck5876]

theorem rawRowCheck5877 : GramPolynomial.normalizedRow 1 ![1, 0, 1, -2, 1, -1] GramFunctions.Block2.form5 = rawRow5877 := by decide +kernel

theorem rowCheck5877 : row5877 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5877 := by decide +kernel

theorem rowEval5877 (x : Key → ℝ) : Integer.Sparse.eval row5877 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, -2, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5877, Integer.Sparse.eval_collectBalanced, rawRowCheck5877]

theorem rawRowCheck5878 : GramPolynomial.normalizedRow 1 ![1, 0, 1, -1, -2, 1] GramFunctions.Block2.form5 = rawRow5878 := by decide +kernel

theorem rowCheck5878 : row5878 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5878 := by decide +kernel

theorem rowEval5878 (x : Key → ℝ) : Integer.Sparse.eval row5878 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, -1, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5878, Integer.Sparse.eval_collectBalanced, rawRowCheck5878]

theorem rawRowCheck5879 : GramPolynomial.normalizedRow 1 ![1, 0, 1, -1, 1, -2] GramFunctions.Block2.form5 = rawRow5879 := by decide +kernel

theorem rowCheck5879 : row5879 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5879 := by decide +kernel

theorem rowEval5879 (x : Key → ℝ) : Integer.Sparse.eval row5879 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, -1, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5879, Integer.Sparse.eval_collectBalanced, rawRowCheck5879]

theorem rawRowCheck5880 : GramPolynomial.normalizedRow 1 ![1, 0, 1, 1, -2, -1] GramFunctions.Block2.form5 = rawRow5880 := by decide +kernel

theorem rowCheck5880 : row5880 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5880 := by decide +kernel

theorem rowEval5880 (x : Key → ℝ) : Integer.Sparse.eval row5880 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, 1, -2, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5880, Integer.Sparse.eval_collectBalanced, rawRowCheck5880]

theorem rawRowCheck5881 : GramPolynomial.normalizedRow 1 ![1, 0, 1, 1, -1, -2] GramFunctions.Block2.form5 = rawRow5881 := by decide +kernel

theorem rowCheck5881 : row5881 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5881 := by decide +kernel

theorem rowEval5881 (x : Key → ℝ) : Integer.Sparse.eval row5881 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 0, 1, 1, -1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5881, Integer.Sparse.eval_collectBalanced, rawRowCheck5881]

theorem rawRowCheck5882 : GramPolynomial.normalizedRow 1 ![1, 1, -2, -1, 0, 1] GramFunctions.Block2.form5 = rawRow5882 := by decide +kernel

theorem rowCheck5882 : row5882 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5882 := by decide +kernel

theorem rowEval5882 (x : Key → ℝ) : Integer.Sparse.eval row5882 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -2, -1, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5882, Integer.Sparse.eval_collectBalanced, rawRowCheck5882]

theorem rawRowCheck5883 : GramPolynomial.normalizedRow 1 ![1, 1, -2, -1, 1, 0] GramFunctions.Block2.form5 = rawRow5883 := by decide +kernel

theorem rowCheck5883 : row5883 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5883 := by decide +kernel

theorem rowEval5883 (x : Key → ℝ) : Integer.Sparse.eval row5883 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -2, -1, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5883, Integer.Sparse.eval_collectBalanced, rawRowCheck5883]

theorem rawRowCheck5884 : GramPolynomial.normalizedRow 1 ![1, 1, -2, 0, -1, 1] GramFunctions.Block2.form5 = rawRow5884 := by decide +kernel

theorem rowCheck5884 : row5884 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5884 := by decide +kernel

theorem rowEval5884 (x : Key → ℝ) : Integer.Sparse.eval row5884 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -2, 0, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5884, Integer.Sparse.eval_collectBalanced, rawRowCheck5884]

theorem rawRowCheck5885 : GramPolynomial.normalizedRow 1 ![1, 1, -2, 0, 1, -1] GramFunctions.Block2.form5 = rawRow5885 := by decide +kernel

theorem rowCheck5885 : row5885 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5885 := by decide +kernel

theorem rowEval5885 (x : Key → ℝ) : Integer.Sparse.eval row5885 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -2, 0, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5885, Integer.Sparse.eval_collectBalanced, rawRowCheck5885]

theorem rawRowCheck5886 : GramPolynomial.normalizedRow 1 ![1, 1, -1, -2, 0, 1] GramFunctions.Block2.form5 = rawRow5886 := by decide +kernel

theorem rowCheck5886 : row5886 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5886 := by decide +kernel

theorem rowEval5886 (x : Key → ℝ) : Integer.Sparse.eval row5886 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -1, -2, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5886, Integer.Sparse.eval_collectBalanced, rawRowCheck5886]

theorem rawRowCheck5887 : GramPolynomial.normalizedRow 1 ![1, 1, -1, -2, 1, 0] GramFunctions.Block2.form5 = rawRow5887 := by decide +kernel

theorem rowCheck5887 : row5887 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5887 := by decide +kernel

theorem rowEval5887 (x : Key → ℝ) : Integer.Sparse.eval row5887 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -1, -2, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5887, Integer.Sparse.eval_collectBalanced, rawRowCheck5887]

end MUB6.Certificate.GramRows

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramRows_Block70
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramRows

open GramNormalization

theorem rawRowCheck5888 : GramPolynomial.normalizedRow 1 ![1, 1, -1, 1, -2, 0] GramFunctions.Block2.form5 = rawRow5888 := by decide +kernel

theorem rowCheck5888 : row5888 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5888 := by decide +kernel

theorem rowEval5888 (x : Key → ℝ) : Integer.Sparse.eval row5888 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -1, 1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5888, Integer.Sparse.eval_collectBalanced, rawRowCheck5888]

theorem rawRowCheck5889 : GramPolynomial.normalizedRow 1 ![1, 1, -1, 1, 0, -2] GramFunctions.Block2.form5 = rawRow5889 := by decide +kernel

theorem rowCheck5889 : row5889 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5889 := by decide +kernel

theorem rowEval5889 (x : Key → ℝ) : Integer.Sparse.eval row5889 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, -1, 1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5889, Integer.Sparse.eval_collectBalanced, rawRowCheck5889]

theorem rawRowCheck5890 : GramPolynomial.normalizedRow 1 ![1, 1, 0, -2, -1, 1] GramFunctions.Block2.form5 = rawRow5890 := by decide +kernel

theorem rowCheck5890 : row5890 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5890 := by decide +kernel

theorem rowEval5890 (x : Key → ℝ) : Integer.Sparse.eval row5890 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 0, -2, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5890, Integer.Sparse.eval_collectBalanced, rawRowCheck5890]

theorem rawRowCheck5891 : GramPolynomial.normalizedRow 1 ![1, 1, 0, -2, 1, -1] GramFunctions.Block2.form5 = rawRow5891 := by decide +kernel

theorem rowCheck5891 : row5891 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5891 := by decide +kernel

theorem rowEval5891 (x : Key → ℝ) : Integer.Sparse.eval row5891 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 0, -2, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5891, Integer.Sparse.eval_collectBalanced, rawRowCheck5891]

theorem rawRowCheck5892 : GramPolynomial.normalizedRow 1 ![1, 1, 0, 1, -2, -1] GramFunctions.Block2.form5 = rawRow5892 := by decide +kernel

theorem rowCheck5892 : row5892 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5892 := by decide +kernel

theorem rowEval5892 (x : Key → ℝ) : Integer.Sparse.eval row5892 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 0, 1, -2, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5892, Integer.Sparse.eval_collectBalanced, rawRowCheck5892]

theorem rawRowCheck5893 : GramPolynomial.normalizedRow 1 ![1, 1, 0, 1, -1, -2] GramFunctions.Block2.form5 = rawRow5893 := by decide +kernel

theorem rowCheck5893 : row5893 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5893 := by decide +kernel

theorem rowEval5893 (x : Key → ℝ) : Integer.Sparse.eval row5893 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 0, 1, -1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5893, Integer.Sparse.eval_collectBalanced, rawRowCheck5893]

theorem rawRowCheck5894 : GramPolynomial.normalizedRow 1 ![1, 1, 1, -1, -2, 0] GramFunctions.Block2.form5 = rawRow5894 := by decide +kernel

theorem rowCheck5894 : row5894 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5894 := by decide +kernel

theorem rowEval5894 (x : Key → ℝ) : Integer.Sparse.eval row5894 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 1, -1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck5894, Integer.Sparse.eval_collectBalanced, rawRowCheck5894]

theorem rawRowCheck5895 : GramPolynomial.normalizedRow 1 ![1, 1, 1, -1, 0, -2] GramFunctions.Block2.form5 = rawRow5895 := by decide +kernel

theorem rowCheck5895 : row5895 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5895 := by decide +kernel

theorem rowEval5895 (x : Key → ℝ) : Integer.Sparse.eval row5895 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 1, -1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5895, Integer.Sparse.eval_collectBalanced, rawRowCheck5895]

theorem rawRowCheck5896 : GramPolynomial.normalizedRow 1 ![1, 1, 1, 0, -2, -1] GramFunctions.Block2.form5 = rawRow5896 := by decide +kernel

theorem rowCheck5896 : row5896 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5896 := by decide +kernel

theorem rowEval5896 (x : Key → ℝ) : Integer.Sparse.eval row5896 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 1, 0, -2, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck5896, Integer.Sparse.eval_collectBalanced, rawRowCheck5896]

theorem rawRowCheck5897 : GramPolynomial.normalizedRow 1 ![1, 1, 1, 0, -1, -2] GramFunctions.Block2.form5 = rawRow5897 := by decide +kernel

theorem rowCheck5897 : row5897 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow5897 := by decide +kernel

theorem rowEval5897 (x : Key → ℝ) : Integer.Sparse.eval row5897 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 1 ![1, 1, 1, 0, -1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck5897, Integer.Sparse.eval_collectBalanced, rawRowCheck5897]

end MUB6.Certificate.GramRows

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramEntries_Block2Row5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block2

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryCheck5_5 : entry5_5 =
    Integer.Sparse.collectLevels keyLess GramFunctions.Block2.form5.size
      (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block2.form5.terms k).coefficient) (rows5_5 k)) := by decide +kernel

theorem rowsSound5_5 (k : Fin GramFunctions.Block2.form5.size) (x : Key → ℝ) :
    Integer.Sparse.eval (rows5_5 k) x =
      Integer.Sparse.eval (normalizedRow (GramFunctions.Block2.form5.terms k).tag (GramFunctions.Block2.form5.terms k).charge GramFunctions.Block2.form5) x := by
  fin_cases k
  · exact rowEval5858 x
  · exact rowEval5859 x
  · exact rowEval5860 x
  · exact rowEval5861 x
  · exact rowEval5862 x
  · exact rowEval5863 x
  · exact rowEval5864 x
  · exact rowEval5865 x
  · exact rowEval5866 x
  · exact rowEval5867 x
  · exact rowEval5868 x
  · exact rowEval5869 x
  · exact rowEval5870 x
  · exact rowEval5871 x
  · exact rowEval5872 x
  · exact rowEval5873 x
  · exact rowEval5874 x
  · exact rowEval5875 x
  · exact rowEval5876 x
  · exact rowEval5877 x
  · exact rowEval5878 x
  · exact rowEval5879 x
  · exact rowEval5880 x
  · exact rowEval5881 x
  · exact rowEval5882 x
  · exact rowEval5883 x
  · exact rowEval5884 x
  · exact rowEval5885 x
  · exact rowEval5886 x
  · exact rowEval5887 x
  · exact rowEval5888 x
  · exact rowEval5889 x
  · exact rowEval5890 x
  · exact rowEval5891 x
  · exact rowEval5892 x
  · exact rowEval5893 x
  · exact rowEval5894 x
  · exact rowEval5895 x
  · exact rowEval5896 x
  · exact rowEval5897 x

theorem entryEval5_5 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval entry5_5 (GramNormalization.eval B) = GramFunctions.Block2.form5.mixedGram GramFunctions.Block2.form5 B := by
  rw [entryCheck5_5, collectWeightedRows_eval, mixedGram_eq_rows GramFunctions.Block2.form5 GramFunctions.Block2.form5 B hB]
  apply Finset.sum_congr rfl
  intro k _
  rw [rowsSound5_5]

end MUB6.Certificate.GramEntries.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramRows_Block71
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramRows

open GramNormalization

theorem rawRowCheck6098 : GramPolynomial.normalizedRow 0 ![2, -2, -1, 0, 0, 1] GramFunctions.Block2.form5 = rawRow6098 := by decide +kernel

theorem rowCheck6098 : row6098 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6098 := by decide +kernel

theorem rowEval6098 (x : Key → ℝ) : Integer.Sparse.eval row6098 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, -1, 0, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6098, Integer.Sparse.eval_collectBalanced, rawRowCheck6098]

theorem rawRowCheck6099 : GramPolynomial.normalizedRow 0 ![2, -2, -1, 0, 1, 0] GramFunctions.Block2.form5 = rawRow6099 := by decide +kernel

theorem rowCheck6099 : row6099 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6099 := by decide +kernel

theorem rowEval6099 (x : Key → ℝ) : Integer.Sparse.eval row6099 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, -1, 0, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6099, Integer.Sparse.eval_collectBalanced, rawRowCheck6099]

theorem rawRowCheck6100 : GramPolynomial.normalizedRow 0 ![2, -2, -1, 1, 0, 0] GramFunctions.Block2.form5 = rawRow6100 := by decide +kernel

theorem rowCheck6100 : row6100 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6100 := by decide +kernel

theorem rowEval6100 (x : Key → ℝ) : Integer.Sparse.eval row6100 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, -1, 1, 0, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6100, Integer.Sparse.eval_collectBalanced, rawRowCheck6100]

theorem rawRowCheck6101 : GramPolynomial.normalizedRow 0 ![2, -2, 0, -1, 0, 1] GramFunctions.Block2.form5 = rawRow6101 := by decide +kernel

theorem rowCheck6101 : row6101 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6101 := by decide +kernel

theorem rowEval6101 (x : Key → ℝ) : Integer.Sparse.eval row6101 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, -1, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6101, Integer.Sparse.eval_collectBalanced, rawRowCheck6101]

theorem rawRowCheck6102 : GramPolynomial.normalizedRow 0 ![2, -2, 0, -1, 1, 0] GramFunctions.Block2.form5 = rawRow6102 := by decide +kernel

theorem rowCheck6102 : row6102 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6102 := by decide +kernel

theorem rowEval6102 (x : Key → ℝ) : Integer.Sparse.eval row6102 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, -1, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6102, Integer.Sparse.eval_collectBalanced, rawRowCheck6102]

theorem rawRowCheck6103 : GramPolynomial.normalizedRow 0 ![2, -2, 0, 0, -1, 1] GramFunctions.Block2.form5 = rawRow6103 := by decide +kernel

theorem rowCheck6103 : row6103 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6103 := by decide +kernel

theorem rowEval6103 (x : Key → ℝ) : Integer.Sparse.eval row6103 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, 0, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6103, Integer.Sparse.eval_collectBalanced, rawRowCheck6103]

theorem rawRowCheck6104 : GramPolynomial.normalizedRow 0 ![2, -2, 0, 0, 1, -1] GramFunctions.Block2.form5 = rawRow6104 := by decide +kernel

theorem rowCheck6104 : row6104 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6104 := by decide +kernel

theorem rowEval6104 (x : Key → ℝ) : Integer.Sparse.eval row6104 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, 0, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6104, Integer.Sparse.eval_collectBalanced, rawRowCheck6104]

theorem rawRowCheck6105 : GramPolynomial.normalizedRow 0 ![2, -2, 0, 1, -1, 0] GramFunctions.Block2.form5 = rawRow6105 := by decide +kernel

theorem rowCheck6105 : row6105 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6105 := by decide +kernel

theorem rowEval6105 (x : Key → ℝ) : Integer.Sparse.eval row6105 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, 1, -1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6105, Integer.Sparse.eval_collectBalanced, rawRowCheck6105]

theorem rawRowCheck6106 : GramPolynomial.normalizedRow 0 ![2, -2, 0, 1, 0, -1] GramFunctions.Block2.form5 = rawRow6106 := by decide +kernel

theorem rowCheck6106 : row6106 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6106 := by decide +kernel

theorem rowEval6106 (x : Key → ℝ) : Integer.Sparse.eval row6106 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 0, 1, 0, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6106, Integer.Sparse.eval_collectBalanced, rawRowCheck6106]

theorem rawRowCheck6107 : GramPolynomial.normalizedRow 0 ![2, -2, 1, -1, 0, 0] GramFunctions.Block2.form5 = rawRow6107 := by decide +kernel

theorem rowCheck6107 : row6107 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6107 := by decide +kernel

theorem rowEval6107 (x : Key → ℝ) : Integer.Sparse.eval row6107 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 1, -1, 0, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6107, Integer.Sparse.eval_collectBalanced, rawRowCheck6107]

theorem rawRowCheck6108 : GramPolynomial.normalizedRow 0 ![2, -2, 1, 0, -1, 0] GramFunctions.Block2.form5 = rawRow6108 := by decide +kernel

theorem rowCheck6108 : row6108 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6108 := by decide +kernel

theorem rowEval6108 (x : Key → ℝ) : Integer.Sparse.eval row6108 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 1, 0, -1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6108, Integer.Sparse.eval_collectBalanced, rawRowCheck6108]

theorem rawRowCheck6109 : GramPolynomial.normalizedRow 0 ![2, -2, 1, 0, 0, -1] GramFunctions.Block2.form5 = rawRow6109 := by decide +kernel

theorem rowCheck6109 : row6109 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6109 := by decide +kernel

theorem rowEval6109 (x : Key → ℝ) : Integer.Sparse.eval row6109 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -2, 1, 0, 0, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6109, Integer.Sparse.eval_collectBalanced, rawRowCheck6109]

theorem rawRowCheck6110 : GramPolynomial.normalizedRow 0 ![2, -1, -2, 0, 0, 1] GramFunctions.Block2.form5 = rawRow6110 := by decide +kernel

theorem rowCheck6110 : row6110 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6110 := by decide +kernel

theorem rowEval6110 (x : Key → ℝ) : Integer.Sparse.eval row6110 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, -2, 0, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6110, Integer.Sparse.eval_collectBalanced, rawRowCheck6110]

theorem rawRowCheck6111 : GramPolynomial.normalizedRow 0 ![2, -1, -2, 0, 1, 0] GramFunctions.Block2.form5 = rawRow6111 := by decide +kernel

theorem rowCheck6111 : row6111 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6111 := by decide +kernel

theorem rowEval6111 (x : Key → ℝ) : Integer.Sparse.eval row6111 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, -2, 0, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6111, Integer.Sparse.eval_collectBalanced, rawRowCheck6111]

theorem rawRowCheck6112 : GramPolynomial.normalizedRow 0 ![2, -1, -2, 1, 0, 0] GramFunctions.Block2.form5 = rawRow6112 := by decide +kernel

theorem rowCheck6112 : row6112 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6112 := by decide +kernel

theorem rowEval6112 (x : Key → ℝ) : Integer.Sparse.eval row6112 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, -2, 1, 0, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6112, Integer.Sparse.eval_collectBalanced, rawRowCheck6112]

theorem rawRowCheck6113 : GramPolynomial.normalizedRow 0 ![2, -1, 0, -2, 0, 1] GramFunctions.Block2.form5 = rawRow6113 := by decide +kernel

theorem rowCheck6113 : row6113 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6113 := by decide +kernel

theorem rowEval6113 (x : Key → ℝ) : Integer.Sparse.eval row6113 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, -2, 0, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6113, Integer.Sparse.eval_collectBalanced, rawRowCheck6113]

theorem rawRowCheck6114 : GramPolynomial.normalizedRow 0 ![2, -1, 0, -2, 1, 0] GramFunctions.Block2.form5 = rawRow6114 := by decide +kernel

theorem rowCheck6114 : row6114 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6114 := by decide +kernel

theorem rowEval6114 (x : Key → ℝ) : Integer.Sparse.eval row6114 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, -2, 1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6114, Integer.Sparse.eval_collectBalanced, rawRowCheck6114]

theorem rawRowCheck6115 : GramPolynomial.normalizedRow 0 ![2, -1, 0, 0, -2, 1] GramFunctions.Block2.form5 = rawRow6115 := by decide +kernel

theorem rowCheck6115 : row6115 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6115 := by decide +kernel

theorem rowEval6115 (x : Key → ℝ) : Integer.Sparse.eval row6115 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, 0, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6115, Integer.Sparse.eval_collectBalanced, rawRowCheck6115]

theorem rawRowCheck6116 : GramPolynomial.normalizedRow 0 ![2, -1, 0, 0, 1, -2] GramFunctions.Block2.form5 = rawRow6116 := by decide +kernel

theorem rowCheck6116 : row6116 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6116 := by decide +kernel

theorem rowEval6116 (x : Key → ℝ) : Integer.Sparse.eval row6116 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, 0, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6116, Integer.Sparse.eval_collectBalanced, rawRowCheck6116]

theorem rawRowCheck6117 : GramPolynomial.normalizedRow 0 ![2, -1, 0, 1, -2, 0] GramFunctions.Block2.form5 = rawRow6117 := by decide +kernel

theorem rowCheck6117 : row6117 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6117 := by decide +kernel

theorem rowEval6117 (x : Key → ℝ) : Integer.Sparse.eval row6117 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, 1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6117, Integer.Sparse.eval_collectBalanced, rawRowCheck6117]

theorem rawRowCheck6118 : GramPolynomial.normalizedRow 0 ![2, -1, 0, 1, 0, -2] GramFunctions.Block2.form5 = rawRow6118 := by decide +kernel

theorem rowCheck6118 : row6118 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6118 := by decide +kernel

theorem rowEval6118 (x : Key → ℝ) : Integer.Sparse.eval row6118 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 0, 1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6118, Integer.Sparse.eval_collectBalanced, rawRowCheck6118]

theorem rawRowCheck6119 : GramPolynomial.normalizedRow 0 ![2, -1, 1, -2, 0, 0] GramFunctions.Block2.form5 = rawRow6119 := by decide +kernel

theorem rowCheck6119 : row6119 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6119 := by decide +kernel

theorem rowEval6119 (x : Key → ℝ) : Integer.Sparse.eval row6119 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 1, -2, 0, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6119, Integer.Sparse.eval_collectBalanced, rawRowCheck6119]

theorem rawRowCheck6120 : GramPolynomial.normalizedRow 0 ![2, -1, 1, 0, -2, 0] GramFunctions.Block2.form5 = rawRow6120 := by decide +kernel

theorem rowCheck6120 : row6120 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6120 := by decide +kernel

theorem rowEval6120 (x : Key → ℝ) : Integer.Sparse.eval row6120 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 1, 0, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6120, Integer.Sparse.eval_collectBalanced, rawRowCheck6120]

theorem rawRowCheck6121 : GramPolynomial.normalizedRow 0 ![2, -1, 1, 0, 0, -2] GramFunctions.Block2.form5 = rawRow6121 := by decide +kernel

theorem rowCheck6121 : row6121 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6121 := by decide +kernel

theorem rowEval6121 (x : Key → ℝ) : Integer.Sparse.eval row6121 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, -1, 1, 0, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6121, Integer.Sparse.eval_collectBalanced, rawRowCheck6121]

theorem rawRowCheck6122 : GramPolynomial.normalizedRow 0 ![2, 0, -2, 0, -1, 1] GramFunctions.Block2.form5 = rawRow6122 := by decide +kernel

theorem rowCheck6122 : row6122 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6122 := by decide +kernel

theorem rowEval6122 (x : Key → ℝ) : Integer.Sparse.eval row6122 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -2, 0, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6122, Integer.Sparse.eval_collectBalanced, rawRowCheck6122]

theorem rawRowCheck6123 : GramPolynomial.normalizedRow 0 ![2, 0, -2, 0, 1, -1] GramFunctions.Block2.form5 = rawRow6123 := by decide +kernel

theorem rowCheck6123 : row6123 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6123 := by decide +kernel

theorem rowEval6123 (x : Key → ℝ) : Integer.Sparse.eval row6123 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -2, 0, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6123, Integer.Sparse.eval_collectBalanced, rawRowCheck6123]

theorem rawRowCheck6124 : GramPolynomial.normalizedRow 0 ![2, 0, -2, 1, -1, 0] GramFunctions.Block2.form5 = rawRow6124 := by decide +kernel

theorem rowCheck6124 : row6124 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6124 := by decide +kernel

theorem rowEval6124 (x : Key → ℝ) : Integer.Sparse.eval row6124 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -2, 1, -1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6124, Integer.Sparse.eval_collectBalanced, rawRowCheck6124]

theorem rawRowCheck6125 : GramPolynomial.normalizedRow 0 ![2, 0, -2, 1, 0, -1] GramFunctions.Block2.form5 = rawRow6125 := by decide +kernel

theorem rowCheck6125 : row6125 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6125 := by decide +kernel

theorem rowEval6125 (x : Key → ℝ) : Integer.Sparse.eval row6125 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -2, 1, 0, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6125, Integer.Sparse.eval_collectBalanced, rawRowCheck6125]

theorem rawRowCheck6126 : GramPolynomial.normalizedRow 0 ![2, 0, -1, 0, -2, 1] GramFunctions.Block2.form5 = rawRow6126 := by decide +kernel

theorem rowCheck6126 : row6126 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6126 := by decide +kernel

theorem rowEval6126 (x : Key → ℝ) : Integer.Sparse.eval row6126 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -1, 0, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6126, Integer.Sparse.eval_collectBalanced, rawRowCheck6126]

theorem rawRowCheck6127 : GramPolynomial.normalizedRow 0 ![2, 0, -1, 0, 1, -2] GramFunctions.Block2.form5 = rawRow6127 := by decide +kernel

theorem rowCheck6127 : row6127 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6127 := by decide +kernel

theorem rowEval6127 (x : Key → ℝ) : Integer.Sparse.eval row6127 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -1, 0, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6127, Integer.Sparse.eval_collectBalanced, rawRowCheck6127]

theorem rawRowCheck6128 : GramPolynomial.normalizedRow 0 ![2, 0, -1, 1, -2, 0] GramFunctions.Block2.form5 = rawRow6128 := by decide +kernel

theorem rowCheck6128 : row6128 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6128 := by decide +kernel

theorem rowEval6128 (x : Key → ℝ) : Integer.Sparse.eval row6128 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -1, 1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6128, Integer.Sparse.eval_collectBalanced, rawRowCheck6128]

theorem rawRowCheck6129 : GramPolynomial.normalizedRow 0 ![2, 0, -1, 1, 0, -2] GramFunctions.Block2.form5 = rawRow6129 := by decide +kernel

theorem rowCheck6129 : row6129 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6129 := by decide +kernel

theorem rowEval6129 (x : Key → ℝ) : Integer.Sparse.eval row6129 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, -1, 1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6129, Integer.Sparse.eval_collectBalanced, rawRowCheck6129]

theorem rawRowCheck6130 : GramPolynomial.normalizedRow 0 ![2, 0, 0, -2, -1, 1] GramFunctions.Block2.form5 = rawRow6130 := by decide +kernel

theorem rowCheck6130 : row6130 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6130 := by decide +kernel

theorem rowEval6130 (x : Key → ℝ) : Integer.Sparse.eval row6130 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 0, -2, -1, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6130, Integer.Sparse.eval_collectBalanced, rawRowCheck6130]

theorem rawRowCheck6131 : GramPolynomial.normalizedRow 0 ![2, 0, 0, -2, 1, -1] GramFunctions.Block2.form5 = rawRow6131 := by decide +kernel

theorem rowCheck6131 : row6131 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6131 := by decide +kernel

theorem rowEval6131 (x : Key → ℝ) : Integer.Sparse.eval row6131 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 0, -2, 1, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6131, Integer.Sparse.eval_collectBalanced, rawRowCheck6131]

theorem rawRowCheck6132 : GramPolynomial.normalizedRow 0 ![2, 0, 0, -1, -2, 1] GramFunctions.Block2.form5 = rawRow6132 := by decide +kernel

theorem rowCheck6132 : row6132 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6132 := by decide +kernel

theorem rowEval6132 (x : Key → ℝ) : Integer.Sparse.eval row6132 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 0, -1, -2, 1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6132, Integer.Sparse.eval_collectBalanced, rawRowCheck6132]

theorem rawRowCheck6133 : GramPolynomial.normalizedRow 0 ![2, 0, 0, -1, 1, -2] GramFunctions.Block2.form5 = rawRow6133 := by decide +kernel

theorem rowCheck6133 : row6133 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6133 := by decide +kernel

theorem rowEval6133 (x : Key → ℝ) : Integer.Sparse.eval row6133 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 0, -1, 1, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6133, Integer.Sparse.eval_collectBalanced, rawRowCheck6133]

theorem rawRowCheck6134 : GramPolynomial.normalizedRow 0 ![2, 0, 1, -2, -1, 0] GramFunctions.Block2.form5 = rawRow6134 := by decide +kernel

theorem rowCheck6134 : row6134 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6134 := by decide +kernel

theorem rowEval6134 (x : Key → ℝ) : Integer.Sparse.eval row6134 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 1, -2, -1, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6134, Integer.Sparse.eval_collectBalanced, rawRowCheck6134]

theorem rawRowCheck6135 : GramPolynomial.normalizedRow 0 ![2, 0, 1, -2, 0, -1] GramFunctions.Block2.form5 = rawRow6135 := by decide +kernel

theorem rowCheck6135 : row6135 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6135 := by decide +kernel

theorem rowEval6135 (x : Key → ℝ) : Integer.Sparse.eval row6135 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 1, -2, 0, -1] GramFunctions.Block2.form5) x := by
  rw [rowCheck6135, Integer.Sparse.eval_collectBalanced, rawRowCheck6135]

theorem rawRowCheck6136 : GramPolynomial.normalizedRow 0 ![2, 0, 1, -1, -2, 0] GramFunctions.Block2.form5 = rawRow6136 := by decide +kernel

theorem rowCheck6136 : row6136 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6136 := by decide +kernel

theorem rowEval6136 (x : Key → ℝ) : Integer.Sparse.eval row6136 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 1, -1, -2, 0] GramFunctions.Block2.form5) x := by
  rw [rowCheck6136, Integer.Sparse.eval_collectBalanced, rawRowCheck6136]

theorem rawRowCheck6137 : GramPolynomial.normalizedRow 0 ![2, 0, 1, -1, 0, -2] GramFunctions.Block2.form5 = rawRow6137 := by decide +kernel

theorem rowCheck6137 : row6137 =
    Integer.Sparse.collectBalanced GramPolynomial.keyLess rawRow6137 := by decide +kernel

theorem rowEval6137 (x : Key → ℝ) : Integer.Sparse.eval row6137 x =
    Integer.Sparse.eval (GramPolynomial.normalizedRow 0 ![2, 0, 1, -1, 0, -2] GramFunctions.Block2.form5) x := by
  rw [rowCheck6137, Integer.Sparse.eval_collectBalanced, rawRowCheck6137]

end MUB6.Certificate.GramRows

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramEntries_Block2Row6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block2

open GramRows GramNormalization GramPolynomial
open scoped BigOperators

theorem entryCheck6_5 : entry6_5 =
    Integer.Sparse.collectLevels keyLess GramFunctions.Block2.form6.size
      (List.ofFn fun k => Integer.Sparse.scale ((GramFunctions.Block2.form6.terms k).coefficient) (rows6_5 k)) := by decide +kernel

theorem rowsSound6_5 (k : Fin GramFunctions.Block2.form6.size) (x : Key → ℝ) :
    Integer.Sparse.eval (rows6_5 k) x =
      Integer.Sparse.eval (normalizedRow (GramFunctions.Block2.form6.terms k).tag (GramFunctions.Block2.form6.terms k).charge GramFunctions.Block2.form5) x := by
  fin_cases k
  · exact rowEval6098 x
  · exact rowEval6099 x
  · exact rowEval6100 x
  · exact rowEval6101 x
  · exact rowEval6102 x
  · exact rowEval6103 x
  · exact rowEval6104 x
  · exact rowEval6105 x
  · exact rowEval6106 x
  · exact rowEval6107 x
  · exact rowEval6108 x
  · exact rowEval6109 x
  · exact rowEval6110 x
  · exact rowEval6111 x
  · exact rowEval6112 x
  · exact rowEval6113 x
  · exact rowEval6114 x
  · exact rowEval6115 x
  · exact rowEval6116 x
  · exact rowEval6117 x
  · exact rowEval6118 x
  · exact rowEval6119 x
  · exact rowEval6120 x
  · exact rowEval6121 x
  · exact rowEval6122 x
  · exact rowEval6123 x
  · exact rowEval6124 x
  · exact rowEval6125 x
  · exact rowEval6126 x
  · exact rowEval6127 x
  · exact rowEval6128 x
  · exact rowEval6129 x
  · exact rowEval6130 x
  · exact rowEval6131 x
  · exact rowEval6132 x
  · exact rowEval6133 x
  · exact rowEval6134 x
  · exact rowEval6135 x
  · exact rowEval6136 x
  · exact rowEval6137 x

theorem entryEval6_5 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval entry6_5 (GramNormalization.eval B) = GramFunctions.Block2.form6.mixedGram GramFunctions.Block2.form5 B := by
  rw [entryCheck6_5, collectWeightedRows_eval, mixedGram_eq_rows GramFunctions.Block2.form6 GramFunctions.Block2.form5 B hB]
  apply Finset.sum_congr rfl
  intro k _
  rw [rowsSound6_5]

end MUB6.Certificate.GramEntries.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramEntries_Block2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramEntries.Block2

theorem entryEvalRow5 (j : Fin 11) (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (entries 5 j) (GramNormalization.eval B) =
      (GramFunctions.Block2.forms 5).mixedGram (GramFunctions.Block2.forms j) B := by
  fin_cases j
  · exact entryEval5_0_e B hB
  · exact entryEval5_1_e B hB
  · exact entryEval5_2_e B hB
  · exact entryEval5_3_e B hB
  · exact entryEval5_4_e B hB
  · exact entryEval5_5 B hB
  · exact (entryEval6_5 B hB).trans
      (GramPolynomial.mixedGram_symm _ _ B hB)
  · exact (entryEval7_5_e B hB).trans
      (GramPolynomial.mixedGram_symm _ _ B hB)
  · exact (entryEval8_5_e B hB).trans
      (GramPolynomial.mixedGram_symm _ _ B hB)
  · exact (entryEval9_5_e B hB).trans
      (GramPolynomial.mixedGram_symm _ _ B hB)
  · exact (entryEval10_5_e B hB).trans
      (GramPolynomial.mixedGram_symm _ _ B hB)

theorem entryEval (i j : Fin 11) (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (entries i j) (GramNormalization.eval B) =
      (GramFunctions.Block2.forms i).mixedGram (GramFunctions.Block2.forms j) B := by
  fin_cases i
  · exact entryEvalRow0_e j B hB
  · exact entryEvalRow1_e j B hB
  · exact entryEvalRow2_e j B hB
  · exact entryEvalRow3_e j B hB
  · exact entryEvalRow4_e j B hB
  · exact entryEvalRow5 j B hB
  · exact entryEvalRow6_e j B hB
  · exact entryEvalRow7_e j B hB
  · exact entryEvalRow8_e j B hB
  · exact entryEvalRow9_e j B hB
  · exact entryEvalRow10_e j B hB

end MUB6.Certificate.GramEntries.Block2

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramAssembly_Block2Semantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6.Certificate.GramAssembly.Block2

theorem indexed_entry_eval (i j : Fin 11) (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval (entries i j) (fun k => GramNormalization.eval B (key k)) =
      (GramFunctions.Block2.forms i).mixedGram (GramFunctions.Block2.forms j) B := by
  have he := Integer.Sparse.eval_reindex key (entries i j) (GramNormalization.eval B)
  rw [entries_reindex] at he
  exact he.symm.trans (GramEntries.Block2.entryEval i j B hB)

theorem weights_real (i j : Fin 11) :
    (weights i j : ℝ) = realMatrix GramData.Block2.Z i j := by
  change (weights i j : ℝ) = (GramData.Block2.Z i j : ℝ)
  exact_mod_cast weights_cast i j

theorem polynomial_interpretation_e_oai (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval polynomial (fun k => GramNormalization.eval B (key k)) =
      GramNonnegative.quadratic2 B := by
  rw [polynomial_eval_e]
  unfold GramNonnegative.quadratic2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [indexed_entry_eval i j B hB, weights_real]

end MUB6.Certificate.GramAssembly.Block2

end

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramAssembly.Block2.polynomial_interpretation_e_oai := @OAI.MUB6.Certificate.GramAssembly.Block2.polynomial_interpretation_e_oai
