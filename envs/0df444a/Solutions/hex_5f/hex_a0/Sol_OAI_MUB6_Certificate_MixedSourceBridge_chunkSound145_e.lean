-- Prove2me | solution 1 for OAI.MUB6.Certificate.MixedSourceBridge.chunkSound145_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-09T04:28:37.634185+00:00
-- url     : https://prove2.me/submissions/29739c2c-e0d7-4121-a211-1ae3e112a49f

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_f5.hex_a2.Def_OAIQ106E077
import Definitions.hex_4f.hex_5e.Def_OAIQ106E086
import Definitions.hex_e8.hex_76.Def_OAIQ106E119
import Definitions.hex_98.hex_6d.Def_OAIQ106E140
import Definitions.hex_56.hex_21.Def_OAIQ106E141
import Definitions.hex_95.hex_b8.Def_OAIQ106E142
import Definitions.hex_b5.hex_f2.Def_OAIQ106E143
import Definitions.hex_9c.hex_b1.Def_OAIQ106E144
import Definitions.hex_2f.hex_58.Def_OAIQ106E145
import Definitions.hex_20.hex_87.Def_OAIQ106E146
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Definitions.hex_a1.hex_ba.Def_OAIQ106E148
import Definitions.hex_e2.hex_5a.Def_OAIQ106E170
import Theorems.hex_04.hex_54.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2321_e
import Theorems.hex_0e.hex_06.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2322_e
import Theorems.hex_9a.hex_4f.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2323_e
import Theorems.hex_25.hex_4d.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2324_e
import Theorems.hex_fb.hex_23.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2325_e
import Theorems.hex_05.hex_99.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2326_e
import Theorems.hex_2d.hex_8e.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2327_e
import Theorems.hex_e9.hex_19.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2328_e
import Theorems.hex_b8.hex_f3.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2329_e
import Theorems.hex_2b.hex_a3.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2330_e
import Theorems.hex_36.hex_32.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2331_e
import Theorems.hex_d2.hex_27.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2332_e
import Theorems.hex_97.hex_81.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2333_e
import Theorems.hex_b3.hex_92.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2334_e
import Theorems.hex_17.hex_7e.Thm_OAI_MUB6_Certificate_MixedSourceBridge_rowSound2335_e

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

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Hadamard
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix

namespace MUB6

theorem IsHadamard.row_gram {H : CMatrix} (hH : IsHadamard H) :
    H * Hᴴ = (6 : ℂ) • (1 : CMatrix) := by
  have hl : ((6 : ℂ)⁻¹ • Hᴴ) * H = (1 : CMatrix) := by
    rw [smul_mul_assoc, hH.2, smul_smul]
    norm_num
  have hr := mul_eq_one_comm.mp hl
  rw [mul_smul_comm] at hr
  have hs := congrArg (fun M : CMatrix => (6 : ℂ) • M) hr
  simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), one_smul]
    using hs

theorem IsHadamard.column_orthogonal {H : CMatrix} (hH : IsHadamard H)
    (i j : Coord) :
    ∑ k, conj (H k i) * H k j = if i = j then 6 else 0 := by
  have h := congrArg (fun M : CMatrix => M i j) hH.2
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem IsHadamard.row_orthogonal {H : CMatrix} (hH : IsHadamard H)
    (i j : Coord) :
    ∑ k, H i k * conj (H j k) = if i = j then 6 else 0 := by
  have h := congrArg (fun M : CMatrix => M i j) hH.row_gram
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem IsHadamard.transpose {H : CMatrix} (hH : IsHadamard H) :
    IsHadamard H.transpose := by
  refine ⟨fun i j => hH.1 j i, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using
    hH.row_orthogonal j i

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

theorem average_add (f g : ι → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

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

theorem average_comm (f : ι → κ → ℝ) :
    average (fun i => average (fun k => f i k)) =
      average (fun k => average (fun i => f i k)) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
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

theorem sum_split_embedding (e : A ↪ B) (f : B → V) :
    (∑ b, f b) = (∑ a, f (e a)) + ∑ b : {b // b ∉ Set.range e}, f b := by
  classical
  let E : A ⊕ {b // b ∉ Set.range e} ≃ B :=
    (e.toEquivRange.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have h := E.sum_comp f
  simpa [E, Fintype.sum_sum_type, Equiv.trans_apply, Equiv.sumCongr_apply] using h.symm

theorem sum_injective_extension {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) =
      ∑ e : Fin p ↪ B, ∑ b : {b // b ∉ Set.range e}, f e b := by
  classical
  have h := (Equiv.embeddingFinSucc p B).sum_comp
    (fun x : Σ e : Fin p ↪ B, {b // b ∉ Set.range e} => f x.1 x.2)
  simpa [dropFirst, Fintype.sum_sigma] using h

theorem sum_samples_split {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin p ↪ B, ∑ b, f e b) =
      (∑ e : Fin p ↪ B, ∑ j, f e (e j)) +
      ∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0) := by
  classical
  calc
    _ = ∑ e : Fin p ↪ B,
        ((∑ j, f e (e j)) + ∑ b : {b // b ∉ Set.range e}, f e b) := by
      apply Finset.sum_congr rfl
      intro e _
      exact sum_split_embedding e (f e)
    _ = _ := by rw [Finset.sum_add_distrib, sum_injective_extension]

theorem sum_contraction {p : ℕ} (f : (Fin p ↪ B) → B → V)
    (h : ∀ e, ∑ b, f e b = 0) :
    (∑ j : Fin p, ∑ e : Fin p ↪ B, f e (e j)) +
      (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) = 0 := by
  classical
  rw [Finset.sum_comm]
  rw [← sum_samples_split]
  simp [h]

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

/-- The normalized counting identity used for an order-one contraction.
At most n rows are sampled; the saturated boundary case is separate. -/
theorem average_contraction {p n : ℕ} (hp : p < n)
    (f : (Fin p ↪ Fin n) → Fin n → ℝ) (h : ∀ e, ∑ b, f e b = 0) :
    ((n - p : ℕ) : ℝ) *
      average (fun e : Fin (p + 1) ↪ Fin n => f (dropFirst e) (e 0)) +
      (∑ j : Fin p, average (fun e : Fin p ↪ Fin n => f e (e j))) = 0 := by
  have hd : ((n - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
  have hc : ((n - p : ℕ) : ℝ) * (Fintype.card (Fin (p + 1) ↪ Fin n) : ℝ)⁻¹ =
      (Fintype.card (Fin p ↪ Fin n) : ℝ)⁻¹ := by
    rw [embedding_succ_card, Nat.cast_mul, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hs := sum_contraction f h
  simp only [average]
  rw [← mul_assoc, hc, ← Finset.mul_sum, ← mul_add]
  rw [add_comm] at hs
  rw [hs, mul_zero]

/-- At saturation the old labels exhaust the population, so only the occupied
contractions occur. This statement never defines a seven-row moment. -/
theorem saturated_average_contraction (n : ℕ)
    (f : (Fin n ↪ Fin n) → Fin n → ℝ) (h : ∀ e, ∑ b, f e b = 0) :
    (∑ j : Fin n, average (fun e : Fin n ↪ Fin n => f e (e j))) = 0 := by
  simp only [average]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hs : (∑ e : Fin n ↪ Fin n, ∑ j : Fin n, f e (e j)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have he : Function.Bijective e :=
      ⟨e.injective, Finite.surjective_of_injective e.injective⟩
    rw [he.sum_comp]
    exact h e
  rw [hs, mul_zero]

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_MomentSymmetry
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem injectiveMoment_iterated {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    injectiveMoment H A = average (fun ρ : Fin p ↪ Coord =>
      average (fun κ : Fin q ↪ Coord =>
        ((exponentMonomial H A ρ κ).re +
          (exponentMonomial H.transpose A ρ κ).re) / 2)) :=
  average_prod _

theorem injectiveMoment_reverse_iterated {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    (average (fun κ : Fin q ↪ Coord => average (fun ρ : Fin p ↪ Coord =>
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2))) = injectiveMoment H A := by
  rw [average_comm]
  exact (injectiveMoment_iterated H A).symm

theorem exponentMonomial_transpose {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H A.transpose κ ρ = exponentMonomial H.transpose A ρ κ := by
  exact Finset.prod_comm

theorem injectiveMoment_transpose {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    injectiveMoment H A.transpose = injectiveMoment H A := by
  rw [injectiveMoment_iterated, injectiveMoment_iterated, average_comm]
  apply average_congr
  intro ρ
  apply average_congr
  intro κ
  rw [exponentMonomial_transpose, exponentMonomial_transpose]
  simp only [Matrix.transpose_transpose, add_comm]

theorem exponentMonomial_neg {p q : ℕ} (H : CMatrix)
    (hH : ∀ i j, Complex.normSq (H i j) = 1)
    (A : Matrix (Fin p) (Fin q) ℤ) (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H (-A) ρ κ = conj (exponentMonomial H A ρ κ) := by
  simp only [exponentMonomial, Matrix.neg_apply, zpow_neg, map_prod, map_zpow₀]
  apply Finset.prod_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro v _
  rw [← unit_inv_eq_conj (hH (ρ u) (κ v)), inv_zpow]

theorem injectiveMoment_neg {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin p) (Fin q) ℤ) : injectiveMoment H (-A) = injectiveMoment H A := by
  apply average_congr
  intro s
  rw [exponentMonomial_neg H hH.1, exponentMonomial_neg H.transpose hH.transpose.1]
  simp

theorem exponentMonomial_row_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin p))
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H (fun i j => A (σ i) j) ρ κ =
      exponentMonomial H A (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) κ := by
  unfold exponentMonomial
  simpa only [Equiv.embeddingCongr_apply, Function.Embedding.congr_apply,
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => ∏ j, H (ρ (σ.symm i)) (κ j) ^ A i j)

theorem injectiveMoment_row_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin p)) :
    injectiveMoment H (fun i j => A (σ i) j) = injectiveMoment H A := by
  rw [injectiveMoment_iterated H (fun i j => A (σ i) j), injectiveMoment_iterated H A]
  simp_rw [exponentMonomial_row_permutation H A σ,
    exponentMonomial_row_permutation H.transpose A σ]
  exact average_equiv (Equiv.embeddingCongr σ (Equiv.refl Coord))
    (fun ρ : Fin p ↪ Coord => average (fun κ : Fin q ↪ Coord =>
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2))

theorem injectiveMoment_column_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin q)) :
    injectiveMoment H (fun i j => A i (σ j)) = injectiveMoment H A := by
  rw [← injectiveMoment_transpose H (fun i j => A i (σ j))]
  change injectiveMoment H (fun i j => A.transpose (σ i) j) = _
  rw [injectiveMoment_row_permutation, injectiveMoment_transpose]

theorem exponentMonomial_zero_first_row {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (hA : ∀ j, A 0 j = 0)
    (ρ : Fin (p + 1) ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H A ρ κ =
      exponentMonomial H (fun i j => A i.succ j) (Sampling.dropFirst ρ) κ := by
  simp only [exponentMonomial, Fin.prod_univ_succ, hA, zpow_zero,
    Finset.prod_const_one, one_mul]
  rfl

theorem injectiveMoment_zero_first_row {p q : ℕ} (hp : p < 6) (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (hA : ∀ j, A 0 j = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A i.succ j) := by
  rw [injectiveMoment_iterated H A,
    injectiveMoment_iterated H (fun i j => A i.succ j)]
  simp_rw [exponentMonomial_zero_first_row H A hA,
    exponentMonomial_zero_first_row H.transpose A hA]
  exact Sampling.average_dropFirst hp
    (fun ρ : Fin p ↪ Coord => average (fun κ : Fin q ↪ Coord =>
      ((exponentMonomial H (fun i j => A i.succ j) ρ κ).re +
        (exponentMonomial H.transpose (fun i j => A i.succ j) ρ κ).re) / 2))

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_Canonical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small semantic steps used by the generated canonicalization traces. Each
step preserves the actual averaged injective moment. The finite side conditions
(state dimensions, permutation inverses, and zero entries) are checked separately.
-/
noncomputable section
namespace MUB6.Certificate

/-- Move a zero row to the front and delete it. -/
theorem moment_delete_zero_row {p q : ℕ} (hp : p < 6) (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (σ : Equiv.Perm (Fin (p + 1)))
    (hzero : ∀ j, A (σ 0) j = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i.succ) j) := by
  calc
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) j) :=
      (injectiveMoment_row_permutation H A σ).symm
    _ = injectiveMoment H (fun i j => A (σ i.succ) j) :=
      injectiveMoment_zero_first_row hp H _ hzero

/-- The column version uses the transpose symmetry already present in the
manuscript's normalization. -/
theorem moment_delete_zero_column {p q : ℕ} (hq : q < 6) (H : CMatrix)
    (A : Matrix (Fin p) (Fin (q + 1)) ℤ) (σ : Equiv.Perm (Fin (q + 1)))
    (hzero : ∀ i, A i (σ 0) = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A i (σ j.succ)) := by
  calc
    injectiveMoment H A = injectiveMoment H A.transpose :=
      (injectiveMoment_transpose H A).symm
    _ = injectiveMoment H (fun i j => A.transpose (σ i.succ) j) :=
      moment_delete_zero_row hq H A.transpose σ hzero
    _ = injectiveMoment H (fun i j => A i (σ j.succ)) :=
      injectiveMoment_transpose H (fun i j => A i (σ j.succ))

/-- Simultaneous row and column relabeling. -/
theorem moment_permute {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) (τ j)) := by
  calc
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) j) :=
      (injectiveMoment_row_permutation H A σ).symm
    _ = injectiveMoment H (fun i j => A (σ i) (τ j)) :=
      (injectiveMoment_column_permutation H (fun i j => A (σ i) j) τ).symm

end MUB6.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_IntegerMerge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Evaluation-preserving sparse integer merge. Its soundness needs no sorting
hypothesis: ordering is only used to make generated witnesses short. Each merge
can be checked independently by a finite integer-list equality. -/
namespace MUB6.Certificate.Integer.Sparse

variable {ι : Type*}

theorem eval_perm {a b : Sparse ι} (h : a.Perm b) (x : ι → ℝ) :
    eval a x = eval b x := by
  unfold eval
  exact (h.map fun p : ι × ℤ => (p.2 : ℝ) * x p.1).sum_eq

end MUB6.Certificate.Integer.Sparse

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_Interpretation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reindexing and averaging preserve the interpretation of sparse forms.
These algebraic facts connect finite checked coefficients to actual moments. -/
namespace MUB6.Certificate

namespace Sparse

variable {ι κ Ω : Type*}

theorem eval_average [Fintype Ω] (v : Sparse ι) (x : Ω → ι → ℝ) :
    eval v (fun i => average (fun ω => x ω i)) =
      average (fun ω => eval v (x ω)) := by
  induction v with
  | nil => simp
  | cons p v ih =>
    simp only [eval_cons, average_add, average_mul, ih]

end Sparse

end MUB6.Certificate

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_PairAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6.Certificate.MixedSemantics

theorem eval_familyPairVector (B : Fin 7 → Basis) (v : Sparse (Fin 909)) :
    Sparse.eval v (familyPairVector B) =
      familyAverage B (fun H => Sparse.eval v (PairSemantics.momentVector H)) := by
  unfold familyPairVector familyAverage
  rw [Sparse.eval_average]
  apply average_congr
  intro r
  exact Sparse.eval_average v _

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_NumericVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6.Certificate.MixedSemantics

theorem integer_eval_numericVector (B : Fin 7 → Basis) (v : Integer.Sparse (Fin 3237)) :
    Integer.Sparse.eval v (numericVector B) =
      Integer.Sparse.eval (Integer.Sparse.reindex keyMap v) (mixedVector B) := by
  rw [Integer.Sparse.eval_reindex]
  rfl

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSources_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSourceBridge

open MixedSemantics

theorem integer_eval_familyPairVector (B : Fin 7 → Basis)
    (v : Integer.Sparse (Fin 909)) :
    Integer.Sparse.eval v (familyPairVector B) =
      familyAverage B (fun H => Integer.Sparse.eval v (PairSemantics.momentVector H)) := by
  rw [← Integer.Sparse.eval_toRational, eval_familyPairVector]
  simp only [Integer.Sparse.eval_toRational]

theorem pair_row_zero (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (v : Integer.Sparse (Fin 909))
    (h : ∀ H, IsHadamard H → Integer.Sparse.eval v (PairSemantics.momentVector H) = 0) :
    Integer.Sparse.eval v (familyPairVector B) = 0 := by
  rw [integer_eval_familyPairVector]
  unfold familyAverage
  trans average (fun _ : Fin 7 => (0 : ℝ))
  · apply average_congr
    intro r
    trans average (fun _ : Coord => (0 : ℝ))
    · apply average_congr
      intro s
      exact h _ (relativeMatrix_isHadamard B hB r s)
    · exact average_zero
  · exact average_zero

end MUB6.Certificate.MixedSourceBridge

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical129
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4144 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4144 = injectiveMoment H node214 := by
  rfl

theorem canonical4147 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4147 = injectiveMoment H node37 := by
  calc
    injectiveMoment H raw4147 = injectiveMoment H raw4147step0 := by
      have heq : raw4147step0 = -raw4147 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4147).symm
    injectiveMoment H raw4147step0 = injectiveMoment H raw4147step1 := by
      have heq : raw4147step1 = (fun i j => raw4147step0 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4147step0 permutation8 permutation4
    _ = injectiveMoment H node37 := by rfl

theorem canonical4155 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4155 = injectiveMoment H node214 := by
  calc
    injectiveMoment H raw4155 = injectiveMoment H raw4155step0 := by
      have heq : raw4155step0 = (fun i j => raw4155 (permutation11 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4155 permutation11 permutation3
    _ = injectiveMoment H node214 := by rfl

theorem canonical4157 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4157 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw4157 = injectiveMoment H raw4157step0 := by
      have heq : raw4157step0 = raw4157.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw4157).symm
    injectiveMoment H raw4157step0 = injectiveMoment H raw4157step1 := by
      have heq : raw4157step1 = -raw4157step0 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4157step0).symm
    injectiveMoment H raw4157step1 = injectiveMoment H raw4157step2 := by
      have heq : raw4157step2 = (fun i j => raw4157step1 (permutation8 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4157step1 permutation8 permutation3
    _ = injectiveMoment H node32 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical231
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7401 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7401 = injectiveMoment H node259 := by
  calc
    injectiveMoment H raw7401 = injectiveMoment H raw7401step0 := by
      have heq : raw7401step0 = (fun i j => raw7401 (permutation16 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7401 permutation16 permutation4
    _ = injectiveMoment H node259 := by rfl

theorem canonical7403 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7403 = injectiveMoment H node1287 := by
  calc
    injectiveMoment H raw7403 = injectiveMoment H raw7403step0 := by
      have heq : raw7403step0 = -raw7403 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7403).symm
    injectiveMoment H raw7403step0 = injectiveMoment H raw7403step1 := by
      have heq : raw7403step1 = (fun i j => raw7403step0 (permutation125 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7403step0 permutation125 permutation3
    _ = injectiveMoment H node1287 := by rfl

theorem canonical7405 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7405 = injectiveMoment H node289 := by
  calc
    injectiveMoment H raw7405 = injectiveMoment H raw7405step0 := by
      have hz : ∀ j, raw7405 (permutation104 0) j = 0 := by decide +kernel
      have heq : raw7405step0 = (fun i j => raw7405 (permutation104 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7405 permutation104 hz
    _ = injectiveMoment H node289 := by rfl

theorem canonical7406 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7406 = injectiveMoment H node289 := by
  rfl

theorem canonical7407 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7407 = injectiveMoment H node289 := by
  calc
    injectiveMoment H raw7407 = injectiveMoment H raw7407step0 := by
      have hz : ∀ j, raw7407 (permutation128 0) j = 0 := by decide +kernel
      have heq : raw7407step0 = (fun i j => raw7407 (permutation128 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7407 permutation128 hz
    _ = injectiveMoment H node289 := by rfl

theorem canonical7408 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7408 = injectiveMoment H node53 := by
  calc
    injectiveMoment H raw7408 = injectiveMoment H raw7408step0 := by
      have heq : raw7408step0 = -raw7408 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7408).symm
    injectiveMoment H raw7408step0 = injectiveMoment H raw7408step1 := by
      have heq : raw7408step1 = (fun i j => raw7408step0 (permutation8 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7408step0 permutation8 permutation3
    _ = injectiveMoment H node53 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical233
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7458 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7458 = injectiveMoment H node289 := by
  calc
    injectiveMoment H raw7458 = injectiveMoment H raw7458step0 := by
      have heq : raw7458step0 = (fun i j => raw7458 (permutation11 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7458 permutation11 permutation3
    _ = injectiveMoment H node289 := by rfl

theorem canonical7459 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7459 = injectiveMoment H node58 := by
  calc
    injectiveMoment H raw7459 = injectiveMoment H raw7459step0 := by
      have heq : raw7459step0 = -raw7459 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7459).symm
    injectiveMoment H raw7459step0 = injectiveMoment H raw7459step1 := by
      have heq : raw7459step1 = (fun i j => raw7459step0 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7459step0 permutation8 permutation4
    _ = injectiveMoment H node58 := by rfl

theorem canonical7460 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7460 = injectiveMoment H node58 := by
  calc
    injectiveMoment H raw7460 = injectiveMoment H raw7460step0 := by
      have heq : raw7460step0 = -raw7460 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7460).symm
    injectiveMoment H raw7460step0 = injectiveMoment H raw7460step1 := by
      have hz : ∀ j, raw7460step0 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw7460step1 = (fun i j => raw7460step0 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7460step0 permutation27 hz
    injectiveMoment H raw7460step1 = injectiveMoment H raw7460step2 := by
      have heq : raw7460step2 = (fun i j => raw7460step1 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7460step1 permutation8 permutation4
    _ = injectiveMoment H node58 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical267
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8551 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw8551 = injectiveMoment H node1398 := by
  calc
    injectiveMoment H raw8551 = injectiveMoment H raw8551step0 := by
      have heq : raw8551step0 = -raw8551 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw8551).symm
    injectiveMoment H raw8551step0 = injectiveMoment H raw8551step1 := by
      have heq : raw8551step1 = (fun i j => raw8551step0 (permutation363 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8551step0 permutation363 permutation3
    _ = injectiveMoment H node1398 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical268
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8603 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8603 = injectiveMoment H node1287 := by
  calc
    injectiveMoment H raw8603 = injectiveMoment H raw8603step0 := by
      have hz : ∀ j, raw8603 (permutation221 0) j = 0 := by decide +kernel
      have heq : raw8603step0 = (fun i j => raw8603 (permutation221 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw8603 permutation221 hz
    injectiveMoment H raw8603step0 = injectiveMoment H raw8603step1 := by
      have heq : raw8603step1 = (fun i j => raw8603step0 (permutation38 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8603step0 permutation38 permutation5
    _ = injectiveMoment H node1287 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_MomentContraction
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Orthogonality relations for injective moments. The saturated relation uses
only six-row moments, even though its generating exponent array has seven rows. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem rowMonomial_difference {q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (v w : Fin q) (t : Coord) (κ : Fin q ↪ Coord) :
    rowMonomial H (Pi.single v 1 - Pi.single w 1) t κ =
      H t (κ v) * conj (H t (κ w)) := by
  classical
  simp only [rowMonomial, Pi.sub_apply, zpow_sub₀ (unit_ne_zero (hH.1 _ _)),
    Finset.prod_div_distrib]
  have hv : (∏ j, H t (κ j) ^ ((Pi.single v 1 : Fin q → ℤ) j)) = H t (κ v) := by
    simp [Pi.single_apply]
  have hw : (∏ j, H t (κ j) ^ ((Pi.single w 1 : Fin q → ℤ) j)) = H t (κ w) := by
    simp [Pi.single_apply]
  rw [hv, hw, div_eq_mul_inv, unit_inv_eq_conj (hH.1 _ _)]

theorem rowMonomial_sum_zero {q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (v w : Fin q) (hvw : v ≠ w) (κ : Fin q ↪ Coord) :
    (∑ t, rowMonomial H (Pi.single v 1 - Pi.single w 1) t κ) = 0 := by
  simp_rw [rowMonomial_difference hH]
  have hkwv : κ w ≠ κ v := fun h => hvw (κ.injective h.symm)
  simpa only [hkwv, ite_false, if_false, mul_comm] using hH.column_orthogonal (κ w) (κ v)

theorem contractionMonomial_sum_zero {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    (∑ t, contractionMonomial H A ρ κ t) = 0 := by
  simp only [contractionMonomial, hA, ← Finset.mul_sum, rowMonomial_sum_zero hH v w hvw,
    mul_zero]

theorem contractionMonomial_new {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ)
    (ρ : Fin (p + 1) ↪ Coord) (κ : Fin q ↪ Coord) :
    contractionMonomial H A (Sampling.dropFirst ρ) κ (ρ 0) =
      exponentMonomial H A ρ κ := by
  simp only [contractionMonomial, exponentMonomial, rowMonomial, Fin.prod_univ_succ,
    Sampling.dropFirst_apply]
  exact mul_comm _ _

theorem contractionMonomial_occupied {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) (j : Fin p) :
    contractionMonomial H A ρ κ (ρ j) = exponentMonomial H (mergeFirst A j) ρ κ := by
  classical
  simp only [contractionMonomial, exponentMonomial, mergeFirst,
    zpow_add₀ (unit_ne_zero (hH.1 _ _)), Finset.prod_mul_distrib]
  congr 1
  simp [rowMonomial]

theorem contractionIntegrand_sum_zero {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    (∑ t, contractionIntegrand H A ρ κ t) = 0 := by
  simp only [contractionIntegrand, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Complex.re_sum, contractionMonomial_sum_zero hH A v w hvw hA,
    contractionMonomial_sum_zero hH.transpose A v w hvw hA, Complex.zero_re,
    zero_add, zero_mul]

/-- The coefficient is 6-p, where p is the number of rows other than the
contracted row. Equivalently it is 7 minus the original row count. -/
theorem injectiveMoment_first_row_contraction {p q : ℕ} (hp : p < 6)
    {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1) :
    ((6 - p : ℕ) : ℝ) * injectiveMoment H A +
      (∑ j, injectiveMoment H (mergeFirst A j)) = 0 := by
  have ht (κ : Fin q ↪ Coord) := Sampling.average_contraction hp
    (fun ρ t => contractionIntegrand H A ρ κ t)
    (fun ρ => contractionIntegrand_sum_zero hH A v w hvw hA ρ κ)
  have hav : average (fun κ : Fin q ↪ Coord =>
      ((6 - p : ℕ) : ℝ) *
        average (fun ρ : Fin (p + 1) ↪ Coord =>
          contractionIntegrand H A (Sampling.dropFirst ρ) κ (ρ 0)) +
        ∑ j : Fin p, average (fun ρ : Fin p ↪ Coord =>
          contractionIntegrand H A ρ κ (ρ j))) = 0 := by
    simp only [ht, average_zero]
  rw [average_add, average_mul, average_sum] at hav
  simp only [contractionIntegrand, contractionMonomial_new,
    contractionMonomial_occupied hH, contractionMonomial_occupied hH.transpose] at hav
  simp only [injectiveMoment_reverse_iterated] at hav
  exact hav

/-- The seven-row boundary equation. All six terms are moments of six-row
matrices. There is no term for sampling seven distinct labels from six. -/
theorem injectiveMoment_seven_row_boundary {q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin 7) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1) :
    (∑ j : Fin 6, injectiveMoment H (mergeFirst A j)) = 0 := by
  have ht (κ : Fin q ↪ Coord) := Sampling.saturated_average_contraction 6
    (fun ρ t => contractionIntegrand H A ρ κ t)
    (fun ρ => contractionIntegrand_sum_zero hH A v w hvw hA ρ κ)
  have hav : average (fun κ : Fin q ↪ Coord => ∑ j : Fin 6,
      average (fun ρ : Fin 6 ↪ Coord => contractionIntegrand H A ρ κ (ρ j))) = 0 := by
    simp only [ht, average_zero]
  rw [average_sum] at hav
  simp only [contractionIntegrand, contractionMonomial_occupied hH,
    contractionMonomial_occupied hH.transpose] at hav
  simp only [injectiveMoment_reverse_iterated] at hav
  exact hav

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical125
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4006 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4006 = injectiveMoment H node636 := by
  rfl

theorem canonical4007 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4007 = injectiveMoment H node192 := by
  rfl

theorem canonical4014 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4014 = injectiveMoment H node195 := by
  calc
    injectiveMoment H raw4014 = injectiveMoment H raw4014step0 := by
      have heq : raw4014step0 = (fun i j => raw4014 (permutation10 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4014 permutation10 permutation3
    _ = injectiveMoment H node195 := by rfl

theorem canonical4015 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4015 = injectiveMoment H node28 := by
  calc
    injectiveMoment H raw4015 = injectiveMoment H raw4015step0 := by
      have heq : raw4015step0 = -raw4015 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4015).symm
    injectiveMoment H raw4015step0 = injectiveMoment H raw4015step1 := by
      have heq : raw4015step1 = (fun i j => raw4015step0 (permutation8 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4015step0 permutation8 permutation3
    _ = injectiveMoment H node28 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical230
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7363 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7363 = injectiveMoment H node734 := by
  calc
    injectiveMoment H raw7363 = injectiveMoment H raw7363step0 := by
      have heq : raw7363step0 = (fun i j => raw7363 (permutation57 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7363 permutation57 permutation3
    _ = injectiveMoment H node734 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical89
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical2849 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw2849 = injectiveMoment H node37 := by
  rfl

theorem canonical2861 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw2861 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw2861 = injectiveMoment H raw2861step0 := by
      have heq : raw2861step0 = raw2861.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw2861).symm
    injectiveMoment H raw2861step0 = injectiveMoment H raw2861step1 := by
      have heq : raw2861step1 = (fun i j => raw2861step0 (permutation6 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw2861step0 permutation6 permutation5
    _ = injectiveMoment H node63 := by rfl

theorem canonical2864 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw2864 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw2864 = injectiveMoment H raw2864step0 := by
      have heq : raw2864step0 = raw2864.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw2864).symm
    injectiveMoment H raw2864step0 = injectiveMoment H raw2864step1 := by
      have heq : raw2864step1 = (fun i j => raw2864step0 (permutation6 i) (permutation7 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw2864step0 permutation6 permutation7
    _ = injectiveMoment H node63 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical35 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw35 = injectiveMoment H node7 := by
  calc
    injectiveMoment H raw35 = injectiveMoment H raw35step0 := by
      have heq : raw35step0 = raw35.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw35).symm
    injectiveMoment H raw35step0 = injectiveMoment H raw35step1 := by
      have heq : raw35step1 = (fun i j => raw35step0 (permutation4 i) (permutation1 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw35step0 permutation4 permutation1
    _ = injectiveMoment H node7 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical162
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5210 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5210 = injectiveMoment H node4 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical170
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5458 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5458 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw5458 = injectiveMoment H raw5458step0 := by
      have heq : raw5458step0 = raw5458.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5458).symm
    injectiveMoment H raw5458step0 = injectiveMoment H raw5458step1 := by
      have heq : raw5458step1 = (fun i j => raw5458step0 (permutation6 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5458step0 permutation6 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical173
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5548 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5548 = injectiveMoment H node53 := by
  calc
    injectiveMoment H raw5548 = injectiveMoment H raw5548step0 := by
      have hz : ∀ j, raw5548 (permutation21 0) j = 0 := by decide +kernel
      have heq : raw5548step0 = (fun i j => raw5548 (permutation21 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw5548 permutation21 hz
    _ = injectiveMoment H node53 := by rfl

theorem canonical5550 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5550 = injectiveMoment H node53 := by
  rfl

theorem canonical5551 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5551 = injectiveMoment H node53 := by
  calc
    injectiveMoment H raw5551 = injectiveMoment H raw5551step0 := by
      have hz : ∀ j, raw5551 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw5551step0 = (fun i j => raw5551 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw5551 permutation27 hz
    _ = injectiveMoment H node53 := by rfl

theorem canonical5556 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5556 = injectiveMoment H node8 := by
  calc
    injectiveMoment H raw5556 = injectiveMoment H raw5556step0 := by
      have heq : raw5556step0 = raw5556.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5556).symm
    injectiveMoment H raw5556step0 = injectiveMoment H raw5556step1 := by
      have heq : raw5556step1 = (fun i j => raw5556step0 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5556step0 permutation7 permutation2
    _ = injectiveMoment H node8 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical187
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5989 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5989 = injectiveMoment H node58 := by
  calc
    injectiveMoment H raw5989 = injectiveMoment H raw5989step0 := by
      have heq : raw5989step0 = (fun i j => raw5989 (permutation4 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5989 permutation4 permutation3
    _ = injectiveMoment H node58 := by rfl

theorem canonical5990 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5990 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw5990 = injectiveMoment H raw5990step0 := by
      have heq : raw5990step0 = raw5990.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5990).symm
    injectiveMoment H raw5990step0 = injectiveMoment H raw5990step1 := by
      have heq : raw5990step1 = (fun i j => raw5990step0 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5990step0 permutation7 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical249
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7977 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7977 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw7977 = injectiveMoment H raw7977step0 := by
      have heq : raw7977step0 = raw7977.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw7977).symm
    injectiveMoment H raw7977step0 = injectiveMoment H raw7977step1 := by
      have heq : raw7977step1 = (fun i j => raw7977step0 (permutation5 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7977step0 permutation5 permutation2
    _ = injectiveMoment H node10 := by rfl

theorem canonical7996 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7996 = injectiveMoment H node58 := by
  calc
    injectiveMoment H raw7996 = injectiveMoment H raw7996step0 := by
      have heq : raw7996step0 = (fun i j => raw7996 (permutation5 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7996 permutation5 permutation4
    _ = injectiveMoment H node58 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical250
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8005 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8005 = injectiveMoment H node3 := by
  calc
    injectiveMoment H raw8005 = injectiveMoment H raw8005step0 := by
      have hz : ∀ i, raw8005 i (permutation3 0) = 0 := by decide +kernel
      have heq : raw8005step0 = (fun i j => raw8005 i (permutation3 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8005 permutation3 hz
    _ = injectiveMoment H node3 := by rfl

theorem canonical8006 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8006 = injectiveMoment H node3 := by
  calc
    injectiveMoment H raw8006 = injectiveMoment H raw8006step0 := by
      have hz : ∀ j, raw8006 (permutation7 0) j = 0 := by decide +kernel
      have heq : raw8006step0 = (fun i j => raw8006 (permutation7 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw8006 permutation7 hz
    injectiveMoment H raw8006step0 = injectiveMoment H raw8006step1 := by
      have hz : ∀ i, raw8006step0 i (permutation3 0) = 0 := by decide +kernel
      have heq : raw8006step1 = (fun i j => raw8006step0 i (permutation3 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8006step0 permutation3 hz
    _ = injectiveMoment H node3 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical926 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw926 = injectiveMoment H node3 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical29
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical957 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw957 = injectiveMoment H node129 := by
  rfl

theorem canonical958 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw958 = injectiveMoment H node28 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical182 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw182 = injectiveMoment H node8 := by
  calc
    injectiveMoment H raw182 = injectiveMoment H raw182step0 := by
      have heq : raw182step0 = raw182.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw182).symm
    injectiveMoment H raw182step0 = injectiveMoment H raw182step1 := by
      have heq : raw182step1 = (fun i j => raw182step0 (permutation4 i) (permutation1 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw182step0 permutation4 permutation1
    _ = injectiveMoment H node8 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical215 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw215 = injectiveMoment H node2 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound0
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound2 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node2 = Sparse.eval value2 (momentVector H) := by
  have hc : momentVector H 6 = injectiveMoment H node2 := rfl
  simp [value2, Sparse.eval, hc]

theorem sound3 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node3 = Sparse.eval value3 (momentVector H) := by
  have hc : momentVector H 2 = injectiveMoment H node3 := rfl
  simp [value3, Sparse.eval, hc]

theorem sound4 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node4 = Sparse.eval value4 (momentVector H) := by
  have hc : momentVector H 1 = injectiveMoment H node4 := rfl
  simp [value4, Sparse.eval, hc]

theorem sound7 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node7 = Sparse.eval value7 (momentVector H) := by
  have hc : momentVector H 9 = injectiveMoment H node7 := rfl
  simp [value7, Sparse.eval, hc]

theorem sound8 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node8 = Sparse.eval value8 (momentVector H) := by
  have heq : pivotMatrix8 = (fun u v => node8 (pivotPermutation8 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node8 = injectiveMoment H pivotMatrix8 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix8 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix8 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix8 (0 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix8 (0 : Fin 2) = raw926 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical926 hH).trans (sound3 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix8 (1 : Fin 2)) =
      Sparse.eval value2 (momentVector H) := by
    have heq : mergeFirst pivotMatrix8 (1 : Fin 2) = raw215 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical215 hH).trans (sound2 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node8 + (injectiveMoment H (mergeFirst pivotMatrix8 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix8 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value8, value2, value3, Sparse.eval] at hc ⊢
  linarith

theorem sound10 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node10 = Sparse.eval value10 (momentVector H) := by
  have heq : pivotMatrix10 = (fun u v => node10 (pivotPermutation10 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node10 = injectiveMoment H pivotMatrix10 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix10 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix10 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix10 (0 : Fin 2)) =
      Sparse.eval value4 (momentVector H) := by
    have heq : mergeFirst pivotMatrix10 (0 : Fin 2) = raw5210 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5210 hH).trans (sound4 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix10 (1 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix10 (1 : Fin 2) = raw926 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical926 hH).trans (sound3 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node10 + (injectiveMoment H (mergeFirst pivotMatrix10 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix10 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value10, value3, value4, Sparse.eval] at hc ⊢
  linarith

theorem sound17 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node17 = Sparse.eval value17 (momentVector H) := by
  have hc : momentVector H 257 = injectiveMoment H node17 := rfl
  simp [value17, Sparse.eval, hc]

theorem sound18 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node18 = Sparse.eval value18 (momentVector H) := by
  have hc : momentVector H 60 = injectiveMoment H node18 := rfl
  simp [value18, Sparse.eval, hc]

theorem sound19 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node19 = Sparse.eval value19 (momentVector H) := by
  have hc : momentVector H 32 = injectiveMoment H node19 := rfl
  simp [value19, Sparse.eval, hc]

theorem sound28 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node28 = Sparse.eval value28 (momentVector H) := by
  have hc : momentVector H 70 = injectiveMoment H node28 := rfl
  simp [value28, Sparse.eval, hc]

theorem sound32 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node32 = Sparse.eval value32 (momentVector H) := by
  have hc : momentVector H 35 = injectiveMoment H node32 := rfl
  simp [value32, Sparse.eval, hc]

theorem sound37 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node37 = Sparse.eval value37 (momentVector H) := by
  have hc : momentVector H 13 = injectiveMoment H node37 := rfl
  simp [value37, Sparse.eval, hc]

theorem sound49 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node49 = Sparse.eval value49 (momentVector H) := by
  have heq : pivotMatrix49 = (fun u v => node49.transpose (pivotPermutation49 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node49 = injectiveMoment H pivotMatrix49 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
    rw [injectiveMoment_transpose]
  have hshape : pivotMatrix49 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix49 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix49 (0 : Fin 2)) =
      Sparse.eval value7 (momentVector H) := by
    have heq : mergeFirst pivotMatrix49 (0 : Fin 2) = raw35 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical35 hH).trans (sound7 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix49 (1 : Fin 2)) =
      Sparse.eval value8 (momentVector H) := by
    have heq : mergeFirst pivotMatrix49 (1 : Fin 2) = raw182 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical182 hH).trans (sound8 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node49 + (injectiveMoment H (mergeFirst pivotMatrix49 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix49 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value49, value7, value8, Sparse.eval] at hc ⊢
  linarith

theorem sound53 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node53 = Sparse.eval value53 (momentVector H) := by
  have heq : pivotMatrix53 = (fun u v => node53 (pivotPermutation53 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node53 = injectiveMoment H pivotMatrix53 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix53 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix53 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix53 (0 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix53 (0 : Fin 2) = raw8005 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical8005 hH).trans (sound3 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix53 (1 : Fin 2)) =
      Sparse.eval value8 (momentVector H) := by
    have heq : mergeFirst pivotMatrix53 (1 : Fin 2) = raw5556 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5556 hH).trans (sound8 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node53 + (injectiveMoment H (mergeFirst pivotMatrix53 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix53 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value53, value3, value8, Sparse.eval] at hc ⊢
  linarith

theorem sound58 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node58 = Sparse.eval value58 (momentVector H) := by
  have heq : pivotMatrix58 = (fun u v => node58 (pivotPermutation58 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node58 = injectiveMoment H pivotMatrix58 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix58 0 = Pi.single (0 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix58 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix58 (0 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix58 (0 : Fin 2) = raw8005 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical8005 hH).trans (sound3 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix58 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix58 (1 : Fin 2) = raw5990 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5990 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node58 + (injectiveMoment H (mergeFirst pivotMatrix58 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix58 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value58, value10, value3, Sparse.eval] at hc ⊢
  linarith

theorem sound63 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node63 = Sparse.eval value63 (momentVector H) := by
  have heq : pivotMatrix63 = (fun u v => node63.transpose (pivotPermutation63 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node63 = injectiveMoment H pivotMatrix63 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
    rw [injectiveMoment_transpose]
  have hshape : pivotMatrix63 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix63 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix63 (0 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix63 (0 : Fin 2) = raw5458 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5458 hH).trans (sound10 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix63 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix63 (1 : Fin 2) = raw7977 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7977 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node63 + (injectiveMoment H (mergeFirst pivotMatrix63 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix63 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value63, value10, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical320 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw320 = injectiveMoment H node18 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical130
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4162 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4162 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw4162 = injectiveMoment H raw4162step0 := by
      have heq : raw4162step0 = raw4162.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw4162).symm
    injectiveMoment H raw4162step0 = injectiveMoment H raw4162step1 := by
      have heq : raw4162step1 = -raw4162step0 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4162step0).symm
    injectiveMoment H raw4162step1 = injectiveMoment H raw4162step2 := by
      have heq : raw4162step2 = (fun i j => raw4162step1 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4162step1 permutation8 permutation4
    _ = injectiveMoment H node32 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical172
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5506 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5506 = injectiveMoment H node248 := by
  rfl

theorem canonical5507 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5507 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw5507 = injectiveMoment H raw5507step0 := by
      have heq : raw5507step0 = raw5507.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5507).symm
    injectiveMoment H raw5507step0 = injectiveMoment H raw5507step1 := by
      have heq : raw5507step1 = (fun i j => raw5507step0 (permutation8 i) (permutation8 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5507step0 permutation8 permutation8
    _ = injectiveMoment H node32 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical186
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5982 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5982 = injectiveMoment H node58 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical30
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical965 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw965 = injectiveMoment H node49 := by
  calc
    injectiveMoment H raw965 = injectiveMoment H raw965step0 := by
      have heq : raw965step0 = raw965.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw965).symm
    injectiveMoment H raw965step0 = injectiveMoment H raw965step1 := by
      have heq : raw965step1 = (fun i j => raw965step0 (permutation8 i) (permutation8 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw965step0 permutation8 permutation8
    _ = injectiveMoment H node49 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound2
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound129 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node129 = Sparse.eval value129 (momentVector H) := by
  have heq : pivotMatrix129 = (fun u v => node129 (pivotPermutation129 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node129 = injectiveMoment H pivotMatrix129 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix129 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix129 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix129 (0 : Fin 3)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix129 (0 : Fin 3) = raw5550 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5550 hH).trans (sound53 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix129 (1 : Fin 3)) =
      Sparse.eval value49 (momentVector H) := by
    have heq : mergeFirst pivotMatrix129 (1 : Fin 3) = raw965 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical965 hH).trans (sound49 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix129 (2 : Fin 3)) =
      Sparse.eval value28 (momentVector H) := by
    have heq : mergeFirst pivotMatrix129 (2 : Fin 3) = raw958 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical958 hH).trans (sound28 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node129 + (injectiveMoment H (mergeFirst pivotMatrix129 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix129 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix129 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value129, value28, value49, value53, Sparse.eval] at hc ⊢
  linarith

theorem sound188 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node188 = Sparse.eval value188 (momentVector H) := by
  have heq : pivotMatrix188 = (fun u v => node188 (pivotPermutation188 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node188 = injectiveMoment H pivotMatrix188 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix188 0 = Pi.single (0 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix188 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix188 (0 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix188 (0 : Fin 3) = raw5982 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5982 hH).trans (sound58 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix188 (1 : Fin 3)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix188 (1 : Fin 3) = raw2864 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical2864 hH).trans (sound63 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix188 (2 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix188 (2 : Fin 3) = raw2849 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical2849 hH).trans (sound37 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node188 + (injectiveMoment H (mergeFirst pivotMatrix188 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix188 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix188 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value188, value37, value58, value63, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound3
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound192 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node192 = Sparse.eval value192 (momentVector H) := by
  have hc : momentVector H 196 = injectiveMoment H node192 := rfl
  simp [value192, Sparse.eval, hc]

theorem sound195 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node195 = Sparse.eval value195 (momentVector H) := by
  have heq : pivotMatrix195 = (fun u v => node195 (pivotPermutation195 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node195 = injectiveMoment H pivotMatrix195 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix195 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix195 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix195 (0 : Fin 3)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix195 (0 : Fin 3) = raw7408 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7408 hH).trans (sound53 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix195 (1 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix195 (1 : Fin 3) = raw4157 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4157 hH).trans (sound32 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix195 (2 : Fin 3)) =
      Sparse.eval value28 (momentVector H) := by
    have heq : mergeFirst pivotMatrix195 (2 : Fin 3) = raw4015 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4015 hH).trans (sound28 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node195 + (injectiveMoment H (mergeFirst pivotMatrix195 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix195 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix195 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value195, value28, value32, value53, Sparse.eval] at hc ⊢
  linarith

theorem sound214 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node214 = Sparse.eval value214 (momentVector H) := by
  have heq : pivotMatrix214 = (fun u v => node214 (pivotPermutation214 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node214 = injectiveMoment H pivotMatrix214 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix214 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix214 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix214 (0 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (0 : Fin 3) = raw7459 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7459 hH).trans (sound58 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix214 (1 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (1 : Fin 3) = raw4162 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4162 hH).trans (sound32 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix214 (2 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (2 : Fin 3) = raw4147 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4147 hH).trans (sound37 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node214 + (injectiveMoment H (mergeFirst pivotMatrix214 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix214 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix214 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value214, value32, value37, value58, Sparse.eval] at hc ⊢
  linarith

theorem sound248 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node248 = Sparse.eval value248 (momentVector H) := by
  have heq : pivotMatrix248 = (fun u v => node248 (pivotPermutation248 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node248 = injectiveMoment H pivotMatrix248 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix248 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix248 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix248 (0 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix248 (0 : Fin 3) = raw7996 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7996 hH).trans (sound58 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix248 (1 : Fin 3)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix248 (1 : Fin 3) = raw5550 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5550 hH).trans (sound53 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix248 (2 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix248 (2 : Fin 3) = raw5507 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5507 hH).trans (sound32 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node248 + (injectiveMoment H (mergeFirst pivotMatrix248 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix248 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix248 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value248, value32, value53, value58, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical16
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical522 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw522 = injectiveMoment H node188 := by
  calc
    injectiveMoment H raw522 = injectiveMoment H raw522step0 := by
      have heq : raw522step0 = (fun i j => raw522 (permutation27 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw522 permutation27 permutation6
    _ = injectiveMoment H node188 := by rfl

theorem canonical527 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw527 = injectiveMoment H node93 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical17
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical556 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw556 = injectiveMoment H node37 := by
  calc
    injectiveMoment H raw556 = injectiveMoment H raw556step0 := by
      have heq : raw556step0 = (fun i j => raw556 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw556 permutation7 permutation6
    _ = injectiveMoment H node37 := by rfl

theorem canonical565 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw565 = injectiveMoment H node19 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical185
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5949 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5949 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw5949 = injectiveMoment H raw5949step0 := by
      have heq : raw5949step0 = raw5949.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5949).symm
    injectiveMoment H raw5949step0 = injectiveMoment H raw5949step1 := by
      have hz : ∀ i, raw5949step0 i (permutation5 0) = 0 := by decide +kernel
      have heq : raw5949step1 = (fun i j => raw5949step0 i (permutation5 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw5949step0 permutation5 hz
    injectiveMoment H raw5949step1 = injectiveMoment H raw5949step2 := by
      have heq : raw5949step2 = (fun i j => raw5949step1 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5949step1 permutation7 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical255
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8175 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw8175 = injectiveMoment H node1398 := by
  calc
    injectiveMoment H raw8175 = injectiveMoment H raw8175step0 := by
      have heq : raw8175step0 = -raw8175 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw8175).symm
    injectiveMoment H raw8175step0 = injectiveMoment H raw8175step1 := by
      have heq : raw8175step1 = (fun i j => raw8175step0 (permutation364 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8175step0 permutation364 permutation3
    _ = injectiveMoment H node1398 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical7
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical224 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw224 = injectiveMoment H node70 := by
  rfl

theorem canonical241 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw241 = injectiveMoment H node28 := by
  calc
    injectiveMoment H raw241 = injectiveMoment H raw241step0 := by
      have heq : raw241step0 = (fun i j => raw241 (permutation4 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw241 permutation4 permutation5
    _ = injectiveMoment H node28 := by rfl

theorem canonical246 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw246 = injectiveMoment H node17 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical8
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical269 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw269 = injectiveMoment H node305 := by
  rfl

theorem canonical276 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw276 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw276 = injectiveMoment H raw276step0 := by
      have heq : raw276step0 = raw276.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw276).symm
    injectiveMoment H raw276step0 = injectiveMoment H raw276step1 := by
      have hz : ∀ i, raw276step0 i (permutation15 0) = 0 := by decide +kernel
      have heq : raw276step1 = (fun i j => raw276step0 i (permutation15 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw276step0 permutation15 hz
    injectiveMoment H raw276step1 = injectiveMoment H raw276step2 := by
      have heq : raw276step2 = (fun i j => raw276step1 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw276step1 permutation7 permutation6
    _ = injectiveMoment H node32 := by rfl

theorem canonical285 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw285 = injectiveMoment H node248 := by
  calc
    injectiveMoment H raw285 = injectiveMoment H raw285step0 := by
      have heq : raw285step0 = (fun i j => raw285 (permutation13 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw285 permutation13 permutation5
    _ = injectiveMoment H node248 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical9
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical289 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw289 = injectiveMoment H node81 := by
  rfl

theorem canonical312 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw312 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw312 = injectiveMoment H raw312step0 := by
      have heq : raw312step0 = raw312.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw312).symm
    injectiveMoment H raw312step0 = injectiveMoment H raw312step1 := by
      have heq : raw312step1 = (fun i j => raw312step0 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw312step0 permutation7 permutation6
    _ = injectiveMoment H node32 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical704 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw704 = injectiveMoment H node101 := by
  rfl

theorem canonical723 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw723 = injectiveMoment H node259 := by
  calc
    injectiveMoment H raw723 = injectiveMoment H raw723step0 := by
      have hz : ∀ j, raw723 (permutation80 0) j = 0 := by decide +kernel
      have heq : raw723step0 = (fun i j => raw723 (permutation80 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw723 permutation80 hz
    injectiveMoment H raw723step0 = injectiveMoment H raw723step1 := by
      have heq : raw723step1 = (fun i j => raw723step0 (permutation30 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw723step0 permutation30 permutation6
    _ = injectiveMoment H node259 := by rfl

theorem canonical726 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw726 = injectiveMoment H node259 := by
  calc
    injectiveMoment H raw726 = injectiveMoment H raw726step0 := by
      have hz : ∀ j, raw726 (permutation104 0) j = 0 := by decide +kernel
      have heq : raw726step0 = (fun i j => raw726 (permutation104 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw726 permutation104 hz
    injectiveMoment H raw726step0 = injectiveMoment H raw726step1 := by
      have heq : raw726step1 = (fun i j => raw726step0 (permutation30 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw726step0 permutation30 permutation6
    _ = injectiveMoment H node259 := by rfl

theorem canonical728 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw728 = injectiveMoment H node364 := by
  rfl

theorem canonical735 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw735 = injectiveMoment H node259 := by
  calc
    injectiveMoment H raw735 = injectiveMoment H raw735step0 := by
      have heq : raw735step0 = (fun i j => raw735 (permutation30 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw735 permutation30 permutation6
    _ = injectiveMoment H node259 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical24
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical771 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw771 = injectiveMoment H node188 := by
  calc
    injectiveMoment H raw771 = injectiveMoment H raw771step0 := by
      have heq : raw771step0 = -raw771 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw771).symm
    injectiveMoment H raw771step0 = injectiveMoment H raw771step1 := by
      have heq : raw771step1 = (fun i j => raw771step0 (permutation13 i) (permutation8 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw771step0 permutation13 permutation8
    _ = injectiveMoment H node188 := by rfl

theorem canonical784 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw784 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw784 = injectiveMoment H raw784step0 := by
      have heq : raw784step0 = raw784.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw784).symm
    injectiveMoment H raw784step0 = injectiveMoment H raw784step1 := by
      have heq : raw784step1 = (fun i j => raw784step0 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw784step0 permutation7 permutation6
    _ = injectiveMoment H node63 := by rfl

theorem canonical795 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw795 = injectiveMoment H node37 := by
  calc
    injectiveMoment H raw795 = injectiveMoment H raw795step0 := by
      have heq : raw795step0 = -raw795 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw795).symm
    injectiveMoment H raw795step0 = injectiveMoment H raw795step1 := by
      have heq : raw795step1 = (fun i j => raw795step0 (permutation4 i) (permutation8 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw795step0 permutation4 permutation8
    _ = injectiveMoment H node37 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical25
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical828 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw828 = injectiveMoment H node105 := by
  calc
    injectiveMoment H raw828 = injectiveMoment H raw828step0 := by
      have heq : raw828step0 = (fun i j => raw828 (permutation11 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw828 permutation11 permutation4
    _ = injectiveMoment H node105 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound1
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound70 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node70 = Sparse.eval value70 (momentVector H) := by
  have heq : pivotMatrix70 = (fun u v => node70 (pivotPermutation70 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node70 = injectiveMoment H pivotMatrix70 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix70 0 = Pi.single (1 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix70 1 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix70 (0 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix70 (0 : Fin 3) = raw312 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical312 hH).trans (sound32 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix70 (1 : Fin 3)) =
      Sparse.eval value17 (momentVector H) := by
    have heq : mergeFirst pivotMatrix70 (1 : Fin 3) = raw246 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical246 hH).trans (sound17 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix70 (2 : Fin 3)) =
      Sparse.eval value28 (momentVector H) := by
    have heq : mergeFirst pivotMatrix70 (2 : Fin 3) = raw241 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical241 hH).trans (sound28 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node70 + (injectiveMoment H (mergeFirst pivotMatrix70 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix70 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix70 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value70, value17, value28, value32, Sparse.eval] at hc ⊢
  linarith

theorem sound81 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node81 = Sparse.eval value81 (momentVector H) := by
  have heq : pivotMatrix81 = (fun u v => node81 (pivotPermutation81 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node81 = injectiveMoment H pivotMatrix81 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix81 0 = Pi.single (1 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix81 1 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix81 (0 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix81 (0 : Fin 3) = raw556 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical556 hH).trans (sound37 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix81 (1 : Fin 3)) =
      Sparse.eval value18 (momentVector H) := by
    have heq : mergeFirst pivotMatrix81 (1 : Fin 3) = raw320 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical320 hH).trans (sound18 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix81 (2 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix81 (2 : Fin 3) = raw312 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical312 hH).trans (sound32 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node81 + (injectiveMoment H (mergeFirst pivotMatrix81 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix81 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix81 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value81, value18, value32, value37, Sparse.eval] at hc ⊢
  linarith

theorem sound91 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node91 = Sparse.eval value91 (momentVector H) := by
  have hc : momentVector H 264 = injectiveMoment H node91 := rfl
  simp [value91, Sparse.eval, hc]

theorem sound93 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node93 = Sparse.eval value93 (momentVector H) := by
  have heq : pivotMatrix93 = (fun u v => node93 (pivotPermutation93 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node93 = injectiveMoment H pivotMatrix93 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix93 0 = Pi.single (1 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix93 1 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix93 (0 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix93 (0 : Fin 3) = raw795 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical795 hH).trans (sound37 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix93 (1 : Fin 3)) =
      Sparse.eval value19 (momentVector H) := by
    have heq : mergeFirst pivotMatrix93 (1 : Fin 3) = raw565 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical565 hH).trans (sound19 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix93 (2 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix93 (2 : Fin 3) = raw556 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical556 hH).trans (sound37 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node93 + (injectiveMoment H (mergeFirst pivotMatrix93 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix93 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix93 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value93, value19, value37, Sparse.eval] at hc ⊢
  linarith

theorem sound101 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node101 = Sparse.eval value101 (momentVector H) := by
  have hc : momentVector H 63 = injectiveMoment H node101 := rfl
  simp [value101, Sparse.eval, hc]

theorem sound105 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node105 = Sparse.eval value105 (momentVector H) := by
  have heq : pivotMatrix105 = (fun u v => node105 (pivotPermutation105 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node105 = injectiveMoment H pivotMatrix105 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix105 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix105 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix105 (0 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix105 (0 : Fin 3) = raw556 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical556 hH).trans (sound37 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix105 (1 : Fin 3)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix105 (1 : Fin 3) = raw784 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical784 hH).trans (sound63 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix105 (2 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix105 (2 : Fin 3) = raw795 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical795 hH).trans (sound37 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node105 + (injectiveMoment H (mergeFirst pivotMatrix105 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix105 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix105 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value105, value37, value63, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound4
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound259 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node259 = Sparse.eval value259 (momentVector H) := by
  have heq : pivotMatrix259 = (fun u v => node259 (pivotPermutation259 u) v) := by apply Matrix.ext; unfold pivotMatrix259 node259 pivotPermutation259; decide +kernel
  have hmoment : injectiveMoment H node259 = injectiveMoment H pivotMatrix259 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix259 0 = Pi.single (1 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix259 1 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix259 (0 : Fin 3)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix259 (0 : Fin 3) = raw2861 := by apply Matrix.ext; unfold mergeFirst pivotMatrix259 raw2861; decide +kernel
    rw [heq]
    exact (canonical2861 hH).trans (sound63 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix259 (1 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix259 (1 : Fin 3) = raw5949 := by apply Matrix.ext; unfold mergeFirst pivotMatrix259 raw5949; decide +kernel
    rw [heq]
    exact (canonical5949 hH).trans (sound10 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix259 (2 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix259 (2 : Fin 3) = raw5989 := by apply Matrix.ext; unfold mergeFirst pivotMatrix259 raw5989; decide +kernel
    rw [heq]
    exact (canonical5989 hH).trans (sound58 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node259 + (injectiveMoment H (mergeFirst pivotMatrix259 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix259 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix259 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value259, value10, value58, value63, Sparse.eval] at hc ⊢
  linarith

theorem sound289 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node289 = Sparse.eval value289 (momentVector H) := by
  have heq : pivotMatrix289 = (fun u v => node289 (pivotPermutation289 u) v) := by apply Matrix.ext; unfold pivotMatrix289 node289 pivotPermutation289; decide +kernel
  have hmoment : injectiveMoment H node289 = injectiveMoment H pivotMatrix289 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix289 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix289 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix289 (0 : Fin 3)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix289 (0 : Fin 3) = raw5550 := by apply Matrix.ext; unfold mergeFirst pivotMatrix289 raw5550; decide +kernel
    rw [heq]
    exact (canonical5550 hH).trans (sound53 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix289 (1 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix289 (1 : Fin 3) = raw7996 := by apply Matrix.ext; unfold mergeFirst pivotMatrix289 raw7996; decide +kernel
    rw [heq]
    exact (canonical7996 hH).trans (sound58 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix289 (2 : Fin 3)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix289 (2 : Fin 3) = raw8006 := by apply Matrix.ext; unfold mergeFirst pivotMatrix289 raw8006; decide +kernel
    rw [heq]
    exact (canonical8006 hH).trans (sound3 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node289 + (injectiveMoment H (mergeFirst pivotMatrix289 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix289 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix289 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value289, value3, value53, value58, Sparse.eval] at hc ⊢
  linarith

theorem sound305 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node305 = Sparse.eval value305 (momentVector H) := by
  have heq : pivotMatrix305 = (fun u v => node305 (pivotPermutation305 u) v) := by apply Matrix.ext; unfold pivotMatrix305 node305 pivotPermutation305; decide +kernel
  have hmoment : injectiveMoment H node305 = injectiveMoment H pivotMatrix305 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix305 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix305 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix305 (0 : Fin 4)) =
      Sparse.eval value70 (momentVector H) := by
    have heq : mergeFirst pivotMatrix305 (0 : Fin 4) = raw224 := by apply Matrix.ext; unfold mergeFirst pivotMatrix305 raw224; decide +kernel
    rw [heq]
    exact (canonical224 hH).trans (sound70 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix305 (1 : Fin 4)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix305 (1 : Fin 4) = raw276 := by apply Matrix.ext; unfold mergeFirst pivotMatrix305 raw276; decide +kernel
    rw [heq]
    exact (canonical276 hH).trans (sound32 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix305 (2 : Fin 4)) =
      Sparse.eval value248 (momentVector H) := by
    have heq : mergeFirst pivotMatrix305 (2 : Fin 4) = raw285 := by apply Matrix.ext; unfold mergeFirst pivotMatrix305 raw285; decide +kernel
    rw [heq]
    exact (canonical285 hH).trans (sound248 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix305 (3 : Fin 4)) =
      Sparse.eval value81 (momentVector H) := by
    have heq : mergeFirst pivotMatrix305 (3 : Fin 4) = raw289 := by apply Matrix.ext; unfold mergeFirst pivotMatrix305 raw289; decide +kernel
    rw [heq]
    exact (canonical289 hH).trans (sound81 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node305 + (injectiveMoment H (mergeFirst pivotMatrix305 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix305 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix305 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix305 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value305, value248, value32, value70, value81, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical462 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw462 = injectiveMoment H node325 := by
  rfl

theorem canonical471 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw471 = injectiveMoment H node192 := by
  calc
    injectiveMoment H raw471 = injectiveMoment H raw471step0 := by
      have heq : raw471step0 = (fun i j => raw471 (permutation16 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw471 permutation16 permutation5
    _ = injectiveMoment H node192 := by rfl

theorem canonical475 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw475 = injectiveMoment H node91 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical487 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw487 = injectiveMoment H node214 := by
  calc
    injectiveMoment H raw487 = injectiveMoment H raw487step0 := by
      have heq : raw487step0 = -raw487 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw487).symm
    injectiveMoment H raw487step0 = injectiveMoment H raw487step1 := by
      have hz : ∀ j, raw487step0 (permutation80 0) j = 0 := by decide +kernel
      have heq : raw487step1 = (fun i j => raw487step0 (permutation80 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw487step0 permutation80 hz
    injectiveMoment H raw487step1 = injectiveMoment H raw487step2 := by
      have heq : raw487step2 = (fun i j => raw487step1 (permutation22 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw487step1 permutation22 permutation5
    _ = injectiveMoment H node214 := by rfl

theorem canonical490 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw490 = injectiveMoment H node1287 := by
  calc
    injectiveMoment H raw490 = injectiveMoment H raw490step0 := by
      have heq : raw490step0 = -raw490 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw490).symm
    injectiveMoment H raw490step0 = injectiveMoment H raw490step1 := by
      have heq : raw490step1 = (fun i j => raw490step0 (permutation93 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw490step0 permutation93 permutation5
    _ = injectiveMoment H node1287 := by rfl

theorem canonical491 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw491 = injectiveMoment H node334 := by
  rfl

theorem canonical499 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw499 = injectiveMoment H node214 := by
  calc
    injectiveMoment H raw499 = injectiveMoment H raw499step0 := by
      have heq : raw499step0 = -raw499 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw499).symm
    injectiveMoment H raw499step0 = injectiveMoment H raw499step1 := by
      have heq : raw499step1 = (fun i j => raw499step0 (permutation22 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw499step0 permutation22 permutation5
    _ = injectiveMoment H node214 := by rfl

theorem canonical508 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw508 = injectiveMoment H node37 := by
  calc
    injectiveMoment H raw508 = injectiveMoment H raw508step0 := by
      have hz : ∀ j, raw508 (permutation15 0) j = 0 := by decide +kernel
      have heq : raw508step0 = (fun i j => raw508 (permutation15 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw508 permutation15 hz
    injectiveMoment H raw508step0 = injectiveMoment H raw508step1 := by
      have heq : raw508step1 = (fun i j => raw508step0 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw508step0 permutation7 permutation6
    _ = injectiveMoment H node37 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical693 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw693 = injectiveMoment H node354 := by
  rfl

theorem canonical699 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw699 = injectiveMoment H node214 := by
  calc
    injectiveMoment H raw699 = injectiveMoment H raw699step0 := by
      have heq : raw699step0 = (fun i j => raw699 (permutation19 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw699 permutation19 permutation5
    _ = injectiveMoment H node214 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound11
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound734 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node734 = Sparse.eval value734 (momentVector H) := by
  have heq : pivotMatrix734 = (fun u v => node734 (pivotPermutation734 u) v) := by apply Matrix.ext; unfold pivotMatrix734 node734 pivotPermutation734; decide +kernel
  have hmoment : injectiveMoment H node734 = injectiveMoment H pivotMatrix734 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix734 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix734 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix734 (0 : Fin 4)) =
      Sparse.eval value129 (momentVector H) := by
    have heq : mergeFirst pivotMatrix734 (0 : Fin 4) = raw957 := by apply Matrix.ext; unfold mergeFirst pivotMatrix734 raw957; decide +kernel
    rw [heq]
    exact (canonical957 hH).trans (sound129 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix734 (1 : Fin 4)) =
      Sparse.eval value248 (momentVector H) := by
    have heq : mergeFirst pivotMatrix734 (1 : Fin 4) = raw5506 := by apply Matrix.ext; unfold mergeFirst pivotMatrix734 raw5506; decide +kernel
    rw [heq]
    exact (canonical5506 hH).trans (sound248 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix734 (2 : Fin 4)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix734 (2 : Fin 4) = raw5548 := by apply Matrix.ext; unfold mergeFirst pivotMatrix734 raw5548; decide +kernel
    rw [heq]
    exact (canonical5548 hH).trans (sound53 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix734 (3 : Fin 4)) =
      Sparse.eval value53 (momentVector H) := by
    have heq : mergeFirst pivotMatrix734 (3 : Fin 4) = raw5551 := by apply Matrix.ext; unfold mergeFirst pivotMatrix734 raw5551; decide +kernel
    rw [heq]
    exact (canonical5551 hH).trans (sound53 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node734 + (injectiveMoment H (mergeFirst pivotMatrix734 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix734 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix734 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix734 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value734, value129, value248, value53, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound20
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound1287 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node1287 = Sparse.eval value1287 (momentVector H) := by
  have heq : pivotMatrix1287 = (fun u v => node1287 (pivotPermutation1287 u) v) := by apply Matrix.ext; unfold pivotMatrix1287 node1287 pivotPermutation1287; decide +kernel
  have hmoment : injectiveMoment H node1287 = injectiveMoment H pivotMatrix1287 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix1287 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix1287 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix1287 (0 : Fin 4)) =
      Sparse.eval value214 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1287 (0 : Fin 4) = raw4144 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1287 raw4144; decide +kernel
    rw [heq]
    exact (canonical4144 hH).trans (sound214 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix1287 (1 : Fin 4)) =
      Sparse.eval value259 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1287 (1 : Fin 4) = raw7401 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1287 raw7401; decide +kernel
    rw [heq]
    exact (canonical7401 hH).trans (sound259 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix1287 (2 : Fin 4)) =
      Sparse.eval value289 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1287 (2 : Fin 4) = raw7458 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1287 raw7458; decide +kernel
    rw [heq]
    exact (canonical7458 hH).trans (sound289 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix1287 (3 : Fin 4)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1287 (3 : Fin 4) = raw7460 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1287 raw7460; decide +kernel
    rw [heq]
    exact (canonical7460 hH).trans (sound58 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node1287 + (injectiveMoment H (mergeFirst pivotMatrix1287 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix1287 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix1287 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix1287 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value1287, value214, value259, value289, value58, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical23
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical755 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw755 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw755 = injectiveMoment H raw755step0 := by
      have heq : raw755step0 = raw755.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw755).symm
    injectiveMoment H raw755step0 = injectiveMoment H raw755step1 := by
      have hz : ∀ i, raw755step0 i (permutation15 0) = 0 := by decide +kernel
      have heq : raw755step1 = (fun i j => raw755step0 i (permutation15 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw755step0 permutation15 hz
    injectiveMoment H raw755step1 = injectiveMoment H raw755step2 := by
      have heq : raw755step2 = (fun i j => raw755step1 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw755step1 permutation7 permutation6
    _ = injectiveMoment H node63 := by rfl

theorem canonical763 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw763 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw763 = injectiveMoment H raw763step0 := by
      have heq : raw763step0 = raw763.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw763).symm
    injectiveMoment H raw763step0 = injectiveMoment H raw763step1 := by
      have hz : ∀ i, raw763step0 i (permutation21 0) = 0 := by decide +kernel
      have heq : raw763step1 = (fun i j => raw763step0 i (permutation21 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw763step0 permutation21 hz
    injectiveMoment H raw763step1 = injectiveMoment H raw763step2 := by
      have heq : raw763step2 = (fun i j => raw763step1 (permutation7 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw763step1 permutation7 permutation6
    _ = injectiveMoment H node63 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound5
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound325 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node325 = Sparse.eval value325 (momentVector H) := by
  have heq : pivotMatrix325 = (fun u v => node325 (pivotPermutation325 u) v) := by apply Matrix.ext; unfold pivotMatrix325 node325 pivotPermutation325; decide +kernel
  have hmoment : injectiveMoment H node325 = injectiveMoment H pivotMatrix325 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix325 0 = Pi.single (1 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix325 1 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix325 (0 : Fin 4)) =
      Sparse.eval value101 (momentVector H) := by
    have heq : mergeFirst pivotMatrix325 (0 : Fin 4) = raw704 := by apply Matrix.ext; unfold mergeFirst pivotMatrix325 raw704; decide +kernel
    rw [heq]
    exact (canonical704 hH).trans (sound101 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix325 (1 : Fin 4)) =
      Sparse.eval value214 (momentVector H) := by
    have heq : mergeFirst pivotMatrix325 (1 : Fin 4) = raw499 := by apply Matrix.ext; unfold mergeFirst pivotMatrix325 raw499; decide +kernel
    rw [heq]
    exact (canonical499 hH).trans (sound214 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix325 (2 : Fin 4)) =
      Sparse.eval value91 (momentVector H) := by
    have heq : mergeFirst pivotMatrix325 (2 : Fin 4) = raw475 := by apply Matrix.ext; unfold mergeFirst pivotMatrix325 raw475; decide +kernel
    rw [heq]
    exact (canonical475 hH).trans (sound91 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix325 (3 : Fin 4)) =
      Sparse.eval value192 (momentVector H) := by
    have heq : mergeFirst pivotMatrix325 (3 : Fin 4) = raw471 := by apply Matrix.ext; unfold mergeFirst pivotMatrix325 raw471; decide +kernel
    rw [heq]
    exact (canonical471 hH).trans (sound192 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node325 + (injectiveMoment H (mergeFirst pivotMatrix325 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix325 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix325 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix325 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value325, value101, value192, value214, value91, Sparse.eval] at hc ⊢
  linarith

theorem sound334 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node334 = Sparse.eval value334 (momentVector H) := by
  have heq : pivotMatrix334 = (fun u v => node334 (pivotPermutation334 u) v) := by apply Matrix.ext; unfold pivotMatrix334 node334 pivotPermutation334; decide +kernel
  have hmoment : injectiveMoment H node334 = injectiveMoment H pivotMatrix334 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix334 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix334 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix334 (0 : Fin 4)) =
      Sparse.eval value81 (momentVector H) := by
    have heq : mergeFirst pivotMatrix334 (0 : Fin 4) = raw289 := by apply Matrix.ext; unfold mergeFirst pivotMatrix334 raw289; decide +kernel
    rw [heq]
    exact (canonical289 hH).trans (sound81 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix334 (1 : Fin 4)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix334 (1 : Fin 4) = raw508 := by apply Matrix.ext; unfold mergeFirst pivotMatrix334 raw508; decide +kernel
    rw [heq]
    exact (canonical508 hH).trans (sound37 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix334 (2 : Fin 4)) =
      Sparse.eval value188 (momentVector H) := by
    have heq : mergeFirst pivotMatrix334 (2 : Fin 4) = raw522 := by apply Matrix.ext; unfold mergeFirst pivotMatrix334 raw522; decide +kernel
    rw [heq]
    exact (canonical522 hH).trans (sound188 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix334 (3 : Fin 4)) =
      Sparse.eval value93 (momentVector H) := by
    have heq : mergeFirst pivotMatrix334 (3 : Fin 4) = raw527 := by apply Matrix.ext; unfold mergeFirst pivotMatrix334 raw527; decide +kernel
    rw [heq]
    exact (canonical527 hH).trans (sound93 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node334 + (injectiveMoment H (mergeFirst pivotMatrix334 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix334 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix334 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix334 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value334, value188, value37, value81, value93, Sparse.eval] at hc ⊢
  linarith

theorem sound354 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node354 = Sparse.eval value354 (momentVector H) := by
  have heq : pivotMatrix354 = (fun u v => node354 (pivotPermutation354 u) v) := by apply Matrix.ext; unfold pivotMatrix354 node354 pivotPermutation354; decide +kernel
  have hmoment : injectiveMoment H node354 = injectiveMoment H pivotMatrix354 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix354 0 = Pi.single (1 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix354 1 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix354 (0 : Fin 4)) =
      Sparse.eval value105 (momentVector H) := by
    have heq : mergeFirst pivotMatrix354 (0 : Fin 4) = raw828 := by apply Matrix.ext; unfold mergeFirst pivotMatrix354 raw828; decide +kernel
    rw [heq]
    exact (canonical828 hH).trans (sound105 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix354 (1 : Fin 4)) =
      Sparse.eval value259 (momentVector H) := by
    have heq : mergeFirst pivotMatrix354 (1 : Fin 4) = raw735 := by apply Matrix.ext; unfold mergeFirst pivotMatrix354 raw735; decide +kernel
    rw [heq]
    exact (canonical735 hH).trans (sound259 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix354 (2 : Fin 4)) =
      Sparse.eval value101 (momentVector H) := by
    have heq : mergeFirst pivotMatrix354 (2 : Fin 4) = raw704 := by apply Matrix.ext; unfold mergeFirst pivotMatrix354 raw704; decide +kernel
    rw [heq]
    exact (canonical704 hH).trans (sound101 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix354 (3 : Fin 4)) =
      Sparse.eval value214 (momentVector H) := by
    have heq : mergeFirst pivotMatrix354 (3 : Fin 4) = raw699 := by apply Matrix.ext; unfold mergeFirst pivotMatrix354 raw699; decide +kernel
    rw [heq]
    exact (canonical699 hH).trans (sound214 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node354 + (injectiveMoment H (mergeFirst pivotMatrix354 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix354 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix354 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix354 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value354, value101, value105, value214, value259, Sparse.eval] at hc ⊢
  linarith

theorem sound364 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node364 = Sparse.eval value364 (momentVector H) := by
  have heq : pivotMatrix364 = (fun u v => node364 (pivotPermutation364 u) v) := by apply Matrix.ext; unfold pivotMatrix364 node364 pivotPermutation364; decide +kernel
  have hmoment : injectiveMoment H node364 = injectiveMoment H pivotMatrix364 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix364 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix364 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix364 (0 : Fin 4)) =
      Sparse.eval value188 (momentVector H) := by
    have heq : mergeFirst pivotMatrix364 (0 : Fin 4) = raw522 := by apply Matrix.ext; unfold mergeFirst pivotMatrix364 raw522; decide +kernel
    rw [heq]
    exact (canonical522 hH).trans (sound188 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix364 (1 : Fin 4)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix364 (1 : Fin 4) = raw755 := by apply Matrix.ext; unfold mergeFirst pivotMatrix364 raw755; decide +kernel
    rw [heq]
    exact (canonical755 hH).trans (sound63 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix364 (2 : Fin 4)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix364 (2 : Fin 4) = raw763 := by apply Matrix.ext; unfold mergeFirst pivotMatrix364 raw763; decide +kernel
    rw [heq]
    exact (canonical763 hH).trans (sound63 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix364 (3 : Fin 4)) =
      Sparse.eval value188 (momentVector H) := by
    have heq : mergeFirst pivotMatrix364 (3 : Fin 4) = raw771 := by apply Matrix.ext; unfold mergeFirst pivotMatrix364 raw771; decide +kernel
    rw [heq]
    exact (canonical771 hH).trans (sound188 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node364 + (injectiveMoment H (mergeFirst pivotMatrix364 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix364 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix364 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix364 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value364, value188, value63, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound9
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound636 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node636 = Sparse.eval value636 (momentVector H) := by
  have heq : pivotMatrix636 = (fun u v => node636 (pivotPermutation636 u) v) := by apply Matrix.ext; unfold pivotMatrix636 node636 pivotPermutation636; decide +kernel
  have hmoment : injectiveMoment H node636 = injectiveMoment H pivotMatrix636 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix636 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix636 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix636 (0 : Fin 4)) =
      Sparse.eval value289 (momentVector H) := by
    have heq : mergeFirst pivotMatrix636 (0 : Fin 4) = raw7406 := by apply Matrix.ext; unfold mergeFirst pivotMatrix636 raw7406; decide +kernel
    rw [heq]
    exact (canonical7406 hH).trans (sound289 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix636 (1 : Fin 4)) =
      Sparse.eval value214 (momentVector H) := by
    have heq : mergeFirst pivotMatrix636 (1 : Fin 4) = raw4155 := by apply Matrix.ext; unfold mergeFirst pivotMatrix636 raw4155; decide +kernel
    rw [heq]
    exact (canonical4155 hH).trans (sound214 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix636 (2 : Fin 4)) =
      Sparse.eval value195 (momentVector H) := by
    have heq : mergeFirst pivotMatrix636 (2 : Fin 4) = raw4014 := by apply Matrix.ext; unfold mergeFirst pivotMatrix636 raw4014; decide +kernel
    rw [heq]
    exact (canonical4014 hH).trans (sound195 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix636 (3 : Fin 4)) =
      Sparse.eval value192 (momentVector H) := by
    have heq : mergeFirst pivotMatrix636 (3 : Fin 4) = raw4007 := by apply Matrix.ext; unfold mergeFirst pivotMatrix636 raw4007; decide +kernel
    rw [heq]
    exact (canonical4007 hH).trans (sound192 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node636 + (injectiveMoment H (mergeFirst pivotMatrix636 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix636 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix636 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix636 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value636, value192, value195, value214, value289, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound21
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound1398 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node1398 = Sparse.eval value1398 (momentVector H) := by
  have heq : pivotMatrix1398 = (fun u v => node1398 (pivotPermutation1398 u) v) := by apply Matrix.ext; unfold pivotMatrix1398 node1398 pivotPermutation1398; decide +kernel
  have hmoment : injectiveMoment H node1398 = injectiveMoment H pivotMatrix1398 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix1398 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 5 < 6) hH pivotMatrix1398 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix1398 (0 : Fin 5)) =
      Sparse.eval value305 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1398 (0 : Fin 5) = raw269 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1398 raw269; decide +kernel
    rw [heq]
    exact (canonical269 hH).trans (sound305 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix1398 (1 : Fin 5)) =
      Sparse.eval value325 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1398 (1 : Fin 5) = raw462 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1398 raw462; decide +kernel
    rw [heq]
    exact (canonical462 hH).trans (sound325 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix1398 (2 : Fin 5)) =
      Sparse.eval value214 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1398 (2 : Fin 5) = raw487 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1398 raw487; decide +kernel
    rw [heq]
    exact (canonical487 hH).trans (sound214 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix1398 (3 : Fin 5)) =
      Sparse.eval value1287 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1398 (3 : Fin 5) = raw490 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1398 raw490; decide +kernel
    rw [heq]
    exact (canonical490 hH).trans (sound1287 hH)
  have hm4 : injectiveMoment H (mergeFirst pivotMatrix1398 (4 : Fin 5)) =
      Sparse.eval value334 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1398 (4 : Fin 5) = raw491 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1398 raw491; decide +kernel
    rw [heq]
    exact (canonical491 hH).trans (sound334 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (1 : ℝ) * injectiveMoment H node1398 + (injectiveMoment H (mergeFirst pivotMatrix1398 (0 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1398 (1 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1398 (2 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1398 (3 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1398 (4 : Fin 5))))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3, hm4] at hc
  norm_num [value1398, value1287, value214, value305, value325, value334, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound22
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound1421 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node1421 = Sparse.eval value1421 (momentVector H) := by
  have heq : pivotMatrix1421 = (fun u v => node1421 (pivotPermutation1421 u) v) := by apply Matrix.ext; unfold pivotMatrix1421 node1421 pivotPermutation1421; decide +kernel
  have hmoment : injectiveMoment H node1421 = injectiveMoment H pivotMatrix1421 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix1421 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 5 < 6) hH pivotMatrix1421 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix1421 (0 : Fin 5)) =
      Sparse.eval value1287 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1421 (0 : Fin 5) = raw490 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1421 raw490; decide +kernel
    rw [heq]
    exact (canonical490 hH).trans (sound1287 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix1421 (1 : Fin 5)) =
      Sparse.eval value354 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1421 (1 : Fin 5) = raw693 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1421 raw693; decide +kernel
    rw [heq]
    exact (canonical693 hH).trans (sound354 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix1421 (2 : Fin 5)) =
      Sparse.eval value259 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1421 (2 : Fin 5) = raw723 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1421 raw723; decide +kernel
    rw [heq]
    exact (canonical723 hH).trans (sound259 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix1421 (3 : Fin 5)) =
      Sparse.eval value259 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1421 (3 : Fin 5) = raw726 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1421 raw726; decide +kernel
    rw [heq]
    exact (canonical726 hH).trans (sound259 hH)
  have hm4 : injectiveMoment H (mergeFirst pivotMatrix1421 (4 : Fin 5)) =
      Sparse.eval value364 (momentVector H) := by
    have heq : mergeFirst pivotMatrix1421 (4 : Fin 5) = raw728 := by apply Matrix.ext; unfold mergeFirst pivotMatrix1421 raw728; decide +kernel
    rw [heq]
    exact (canonical728 hH).trans (sound364 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (1 : ℝ) * injectiveMoment H node1421 + (injectiveMoment H (mergeFirst pivotMatrix1421 (0 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1421 (1 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1421 (2 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1421 (3 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix1421 (4 : Fin 5))))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3, hm4] at hc
  norm_num [value1421, value1287, value259, value354, value364, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical269
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8617 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8617 = injectiveMoment H node1287 := by
  calc
    injectiveMoment H raw8617 = injectiveMoment H raw8617step0 := by
      have hz : ∀ j, raw8617 (permutation241 0) j = 0 := by decide +kernel
      have heq : raw8617step0 = (fun i j => raw8617 (permutation241 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw8617 permutation241 hz
    injectiveMoment H raw8617step0 = injectiveMoment H raw8617step1 := by
      have heq : raw8617step1 = (fun i j => raw8617step0 (permutation38 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8617step0 permutation38 permutation5
    _ = injectiveMoment H node1287 := by rfl

theorem canonical8621 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8621 = injectiveMoment H node2787 := by
  calc
    injectiveMoment H raw8621 = injectiveMoment H raw8621step0 := by
      have heq : raw8621step0 = (fun i j => raw8621 (permutation164 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8621 permutation164 permutation5
    _ = injectiveMoment H node2787 := by rfl

theorem canonical8622 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8622 = injectiveMoment H node1421 := by
  calc
    injectiveMoment H raw8622 = injectiveMoment H raw8622step0 := by
      have heq : raw8622step0 = (fun i j => raw8622 (permutation258 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8622 permutation258 permutation3
    _ = injectiveMoment H node1421 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound43
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound2787 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node2787 = Sparse.eval value2787 (momentVector H) := by
  have heq : pivotMatrix2787 = (fun u v => node2787 (pivotPermutation2787 u) v) := by apply Matrix.ext; unfold pivotMatrix2787 node2787 pivotPermutation2787; decide +kernel
  have hmoment : injectiveMoment H node2787 = injectiveMoment H pivotMatrix2787 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix2787 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 5 < 6) hH pivotMatrix2787 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix2787 (0 : Fin 5)) =
      Sparse.eval value636 (momentVector H) := by
    have heq : mergeFirst pivotMatrix2787 (0 : Fin 5) = raw4006 := by apply Matrix.ext; unfold mergeFirst pivotMatrix2787 raw4006; decide +kernel
    rw [heq]
    exact (canonical4006 hH).trans (sound636 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix2787 (1 : Fin 5)) =
      Sparse.eval value734 (momentVector H) := by
    have heq : mergeFirst pivotMatrix2787 (1 : Fin 5) = raw7363 := by apply Matrix.ext; unfold mergeFirst pivotMatrix2787 raw7363; decide +kernel
    rw [heq]
    exact (canonical7363 hH).trans (sound734 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix2787 (2 : Fin 5)) =
      Sparse.eval value1287 (momentVector H) := by
    have heq : mergeFirst pivotMatrix2787 (2 : Fin 5) = raw7403 := by apply Matrix.ext; unfold mergeFirst pivotMatrix2787 raw7403; decide +kernel
    rw [heq]
    exact (canonical7403 hH).trans (sound1287 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix2787 (3 : Fin 5)) =
      Sparse.eval value289 (momentVector H) := by
    have heq : mergeFirst pivotMatrix2787 (3 : Fin 5) = raw7405 := by apply Matrix.ext; unfold mergeFirst pivotMatrix2787 raw7405; decide +kernel
    rw [heq]
    exact (canonical7405 hH).trans (sound289 hH)
  have hm4 : injectiveMoment H (mergeFirst pivotMatrix2787 (4 : Fin 5)) =
      Sparse.eval value289 (momentVector H) := by
    have heq : mergeFirst pivotMatrix2787 (4 : Fin 5) = raw7407 := by apply Matrix.ext; unfold mergeFirst pivotMatrix2787 raw7407; decide +kernel
    rw [heq]
    exact (canonical7407 hH).trans (sound289 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (1 : ℝ) * injectiveMoment H node2787 + (injectiveMoment H (mergeFirst pivotMatrix2787 (0 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix2787 (1 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix2787 (2 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix2787 (3 : Fin 5)) + (injectiveMoment H (mergeFirst pivotMatrix2787 (4 : Fin 5))))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3, hm4] at hc
  norm_num [value2787, value1287, value289, value636, value734, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Boundary9
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_append _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_reindex _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_scale _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem boundarySound265 {H : CMatrix} (hH : IsHadamard H) :
    Integer.Sparse.eval boundaryRow265 (momentVector H) = 0 := by
  have hshape : boundaryMatrix265 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by
    funext j; fin_cases j <;> decide +kernel
  have hc := injectiveMoment_seven_row_boundary hH boundaryMatrix265 2 1 (by decide) hshape
  have hm0 : injectiveMoment H (mergeFirst boundaryMatrix265 (0 : Fin 6)) =
      Sparse.eval value1398 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (0 : Fin 6) = raw8175 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8175 hH).trans (sound1398 hH)
  have hm1 : injectiveMoment H (mergeFirst boundaryMatrix265 (1 : Fin 6)) =
      Sparse.eval value1398 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (1 : Fin 6) = raw8551 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8551 hH).trans (sound1398 hH)
  have hm2 : injectiveMoment H (mergeFirst boundaryMatrix265 (2 : Fin 6)) =
      Sparse.eval value1287 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (2 : Fin 6) = raw8603 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8603 hH).trans (sound1287 hH)
  have hm3 : injectiveMoment H (mergeFirst boundaryMatrix265 (3 : Fin 6)) =
      Sparse.eval value1287 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (3 : Fin 6) = raw8617 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8617 hH).trans (sound1287 hH)
  have hm4 : injectiveMoment H (mergeFirst boundaryMatrix265 (4 : Fin 6)) =
      Sparse.eval value2787 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (4 : Fin 6) = raw8621 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8621 hH).trans (sound2787 hH)
  have hm5 : injectiveMoment H (mergeFirst boundaryMatrix265 (5 : Fin 6)) =
      Sparse.eval value1421 (momentVector H) := by
    have heq : mergeFirst boundaryMatrix265 (5 : Fin 6) = raw8622 := by
      ext u v; fin_cases u <;> fin_cases v <;> decide +kernel
    rw [heq]
    exact (canonical8622 hH).trans (sound1421 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (injectiveMoment H (mergeFirst boundaryMatrix265 (0 : Fin 6)) + (injectiveMoment H (mergeFirst boundaryMatrix265 (1 : Fin 6)) + (injectiveMoment H (mergeFirst boundaryMatrix265 (2 : Fin 6)) + (injectiveMoment H (mergeFirst boundaryMatrix265 (3 : Fin 6)) + (injectiveMoment H (mergeFirst boundaryMatrix265 (4 : Fin 6)) + (injectiveMoment H (mergeFirst boundaryMatrix265 (5 : Fin 6)))))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3, hm4, hm5] at hc
  norm_num [boundaryRow265, value1287, value1398, value1421, value2787, Sparse.eval, Integer.Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSources_Arithmetic145
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSourceBridge

open MixedSemantics

theorem reindexCheck2320 : List.Perm (Integer.Sparse.reindex keyMap MixedData.row2320)
    (Integer.Sparse.reindex Sum.inl PairSemantics.boundaryRow265) := by decide +kernel

end MUB6.Certificate.MixedSourceBridge

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSources_Rows145
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSourceBridge

open MixedSemantics

theorem rowSound2320 (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    Integer.Sparse.eval MixedData.row2320 (numericVector B) = 0 := by
  rw [integer_eval_numericVector, Integer.Sparse.eval_perm reindexCheck2320, Integer.Sparse.eval_reindex]
  exact pair_row_zero B hB PairSemantics.boundaryRow265 (fun _ hH => PairSemantics.boundarySound265 hH)

theorem sourceRowsAt2320 : MixedData.sourceRows (2320 : Fin 2425) =
    MixedData.row2320 := by decide +kernel

theorem sourceRowsAt2321 : MixedData.sourceRows (2321 : Fin 2425) =
    MixedData.row2321 := by decide +kernel

theorem sourceRowsAt2322 : MixedData.sourceRows (2322 : Fin 2425) =
    MixedData.row2322 := by decide +kernel

theorem sourceRowsAt2323 : MixedData.sourceRows (2323 : Fin 2425) =
    MixedData.row2323 := by decide +kernel

theorem sourceRowsAt2324 : MixedData.sourceRows (2324 : Fin 2425) =
    MixedData.row2324 := by decide +kernel

theorem sourceRowsAt2325 : MixedData.sourceRows (2325 : Fin 2425) =
    MixedData.row2325 := by decide +kernel

theorem sourceRowsAt2326 : MixedData.sourceRows (2326 : Fin 2425) =
    MixedData.row2326 := by decide +kernel

theorem sourceRowsAt2327 : MixedData.sourceRows (2327 : Fin 2425) =
    MixedData.row2327 := by decide +kernel

theorem sourceRowsAt2328 : MixedData.sourceRows (2328 : Fin 2425) =
    MixedData.row2328 := by decide +kernel

theorem sourceRowsAt2329 : MixedData.sourceRows (2329 : Fin 2425) =
    MixedData.row2329 := by decide +kernel

theorem sourceRowsAt2330 : MixedData.sourceRows (2330 : Fin 2425) =
    MixedData.row2330 := by decide +kernel

theorem sourceRowsAt2331 : MixedData.sourceRows (2331 : Fin 2425) =
    MixedData.row2331 := by decide +kernel

theorem sourceRowsAt2332 : MixedData.sourceRows (2332 : Fin 2425) =
    MixedData.row2332 := by decide +kernel

theorem sourceRowsAt2333 : MixedData.sourceRows (2333 : Fin 2425) =
    MixedData.row2333 := by decide +kernel

theorem sourceRowsAt2334 : MixedData.sourceRows (2334 : Fin 2425) =
    MixedData.row2334 := by decide +kernel

theorem sourceRowsAt2335 : MixedData.sourceRows (2335 : Fin 2425) =
    MixedData.row2335 := by decide +kernel

theorem chunkSound145_e_oai (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) (k : Fin 2425)
    (hk : k.val / 16 = 145) :
    Integer.Sparse.eval (MixedData.sourceRows k) (numericVector B) = 0 := by
  have heq : k.val = 2320 ∨ k.val = 2321 ∨ k.val = 2322 ∨ k.val = 2323 ∨ k.val = 2324 ∨ k.val = 2325 ∨ k.val = 2326 ∨ k.val = 2327 ∨ k.val = 2328 ∨ k.val = 2329 ∨ k.val = 2330 ∨ k.val = 2331 ∨ k.val = 2332 ∨ k.val = 2333 ∨ k.val = 2334 ∨ k.val = 2335 := by omega
  rcases heq with h2320 | h2321 | h2322 | h2323 | h2324 | h2325 | h2326 | h2327 | h2328 | h2329 | h2330 | h2331 | h2332 | h2333 | h2334 | h2335
  · have he : k = (2320 : Fin 2425) := Fin.ext h2320
    subst k
    rw [sourceRowsAt2320]
    exact rowSound2320 B hB hF
  · have he : k = (2321 : Fin 2425) := Fin.ext h2321
    subst k
    rw [sourceRowsAt2321]
    exact rowSound2321_e B hB hF
  · have he : k = (2322 : Fin 2425) := Fin.ext h2322
    subst k
    rw [sourceRowsAt2322]
    exact rowSound2322_e B hB hF
  · have he : k = (2323 : Fin 2425) := Fin.ext h2323
    subst k
    rw [sourceRowsAt2323]
    exact rowSound2323_e B hB hF
  · have he : k = (2324 : Fin 2425) := Fin.ext h2324
    subst k
    rw [sourceRowsAt2324]
    exact rowSound2324_e B hB hF
  · have he : k = (2325 : Fin 2425) := Fin.ext h2325
    subst k
    rw [sourceRowsAt2325]
    exact rowSound2325_e B hB hF
  · have he : k = (2326 : Fin 2425) := Fin.ext h2326
    subst k
    rw [sourceRowsAt2326]
    exact rowSound2326_e B hB hF
  · have he : k = (2327 : Fin 2425) := Fin.ext h2327
    subst k
    rw [sourceRowsAt2327]
    exact rowSound2327_e B hB hF
  · have he : k = (2328 : Fin 2425) := Fin.ext h2328
    subst k
    rw [sourceRowsAt2328]
    exact rowSound2328_e B hB hF
  · have he : k = (2329 : Fin 2425) := Fin.ext h2329
    subst k
    rw [sourceRowsAt2329]
    exact rowSound2329_e B hB hF
  · have he : k = (2330 : Fin 2425) := Fin.ext h2330
    subst k
    rw [sourceRowsAt2330]
    exact rowSound2330_e B hB hF
  · have he : k = (2331 : Fin 2425) := Fin.ext h2331
    subst k
    rw [sourceRowsAt2331]
    exact rowSound2331_e B hB hF
  · have he : k = (2332 : Fin 2425) := Fin.ext h2332
    subst k
    rw [sourceRowsAt2332]
    exact rowSound2332_e B hB hF
  · have he : k = (2333 : Fin 2425) := Fin.ext h2333
    subst k
    rw [sourceRowsAt2333]
    exact rowSound2333_e B hB hF
  · have he : k = (2334 : Fin 2425) := Fin.ext h2334
    subst k
    rw [sourceRowsAt2334]
    exact rowSound2334_e B hB hF
  · have he : k = (2335 : Fin 2425) := Fin.ext h2335
    subst k
    rw [sourceRowsAt2335]
    exact rowSound2335_e B hB hF

end MUB6.Certificate.MixedSourceBridge

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.MixedSourceBridge.chunkSound145_e_oai := @OAI.MUB6.Certificate.MixedSourceBridge.chunkSound145_e_oai
