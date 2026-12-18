-- Prove2me | solution 1 for WernerNondistill.corollary_9_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:07:14.775327+00:00
-- url     : https://prove2.me/submissions/e60c6c75-b596-4c4a-af2d-095ceb59161d

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill
import Theorems.hex_be.hex_d2.Thm_WernerNondistill_theorem_3_1
import Theorems.hex_86.hex_24.Thm_WernerNondistill_theorem_9_1
import Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined
import Theorems.hex_dc.hex_93.Thm_WernerNondistill_proposition_8_2

open Matrix
open scoped ComplexOrder
open WernerNondistill WernerTwoCopy

namespace C93aux

section general

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Take the copies in `J` from `a` and the others from `b`. -/
def mix (J : Finset κ) (a b : ∀ i, ι i) : ∀ i, ι i := fun i => if i ∈ J then a i else b i

lemma merge_mix (J : Finset κ) (z z' : ∀ i : {i // i ∈ J}, ι i) (x y : ∀ i : {i // i ∉ J}, ι i) :
    mix J (merge J z x) (merge J z' y) = merge J z y := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma merge_symm (J : Finset κ) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    merge J z x = (Equiv.piEquivPiSubtypeProd (· ∈ J) ι).symm (z, x) := rfl

/-- The squared Hilbert–Schmidt norm of a partial trace as a sum over pairs of configurations. -/
lemma frobSq_ptrace (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) := by
  have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ J) ι with he
  set G : (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∈ J}, ι i) →
      (∀ i : {i // i ∈ J}, ι i) → ℂ :=
    fun x y z z' => C (merge J z x) (merge J z y) * star (C (merge J z' x) (merge J z' y)) with hG
  have hL : ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' := by
    unfold frobSq ptraceJ
    simp only [Complex.ofReal_sum, hn, Matrix.of_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
      hG]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hR : ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) =
      ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← merge_symm, ← merge_symm, merge_mix, merge_mix]
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' = ∑ x, ∑ z, ∑ y, ∑ z', G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ z', ∑ y, G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := Finset.sum_comm

end general

section small

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : κ → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

lemma hcast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_finset_one (i0 : κ) (hκ : ∀ i, i = i0) (f : Finset κ → ℝ) :
    ∑ J : Finset κ, f J = f ∅ + f {i0} := by
  have : (Finset.univ : Finset (Finset κ)) = {∅, {i0}} := by
    ext J
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsub : J ⊆ {i0} := fun i _ => by rw [hκ i]; exact Finset.mem_singleton_self _
    exact Finset.subset_singleton_iff.mp hsub
  rw [this, Finset.sum_pair (Finset.singleton_ne_empty i0).symm]

lemma qForm_one (i0 : κ) (hκ : ∀ i, i = i0) (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    qForm α C = frobSq C + α * ‖C.trace‖ ^ 2 := by
  unfold qForm
  rw [sum_finset_one i0 hκ]
  have h0 : frobSq (ptraceJ (∅ : Finset κ) C) = frobSq C := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : mix (∅ : Finset κ) a b = b := by funext i; simp [mix]
    have h2 : mix (∅ : Finset κ) b a = a := by funext i; simp [mix]
    rw [h1, h2, mul_comm]
  have h1 : frobSq (ptraceJ ({i0} : Finset κ) C) = ‖C.trace‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace, hcast]
    have hm : ∀ a b : ∀ i, ι i, mix ({i0} : Finset κ) a b = a := by
      intro a b; funext i; simp [mix, hκ i]
    simp only [hm]
    rw [Matrix.trace, star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag]; ring
  rw [h0, h1]
  simp

end small

section poly

lemma pPoly_zero (k : ℕ) (hk : 2 ≤ k) : pPoly k 0 = 1 := by
  unfold pPoly
  split_ifs with h1 h2
  · have : ∑ l ∈ Finset.range (k / 2), (k.choose (2 * l + 1) : ℝ) * (0 : ℝ) ^ (2 * l + 1) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [zero_pow (by omega), mul_zero]
    rw [this]; ring
  · have hs : ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd,
        (k.choose j : ℝ) * (2 * (0 : ℝ) ^ j + (0 : ℝ) ^ (k - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      rw [zero_pow (by omega), zero_pow (by omega)]; ring
    rw [hs, zero_pow (by omega), zero_pow (by omega)]; ring
  · have hs : ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd,
        (k.choose j : ℝ) * (2 * (0 : ℝ) ^ j + (0 : ℝ) ^ (k - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      rw [zero_pow (by omega), zero_pow (by omega)]; ring
    rw [hs, zero_pow (by omega)]; ring

lemma pPoly_cont (k : ℕ) : Continuous (fun a => pPoly k a) := by
  unfold pPoly
  split_ifs <;> fun_prop

lemma pPoly_nonneg (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ gamma k) :
    0 ≤ pPoly k a := by
  obtain ⟨⟨x, hx, huniq⟩, hg, hpg⟩ := gamma_well_defined k hk
  by_contra hneg
  push Not at hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (pPoly k a) (pPoly k 0) := by
    rw [pPoly_zero k hk]; exact ⟨hneg.le, by norm_num⟩
  obtain ⟨b, hb, hb0'⟩ := intermediate_value_Icc' ha0 (pPoly_cont k).continuousOn hmem
  have hb0 : pPoly k b = 0 := hb0'
  have hb1 : b ≠ 0 := by rintro rfl; rw [pPoly_zero k hk] at hb0; norm_num at hb0
  have hb2 : b ≠ a := by rintro rfl; linarith
  have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb1)
  have hba : b < a := lt_of_le_of_ne hb.2 hb2
  have h1 := huniq b ⟨⟨hbpos, by linarith [hg.2]⟩, hb0⟩
  have h2 := huniq (gamma k) ⟨hg, hpg⟩
  linarith

end poly

section qnonneg

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

lemma qForm_nonneg_of_nonneg (α : ℝ) (hα : 0 ≤ α) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    0 ≤ qForm α C := by
  unfold qForm
  exact Finset.sum_nonneg fun J _ => mul_nonneg (pow_nonneg hα _)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)

end qnonneg

section witness

variable {d : ℕ}

/-- The single-copy block factors of the witness: `P = E₀₀ + E₁₁` on copy `0`, `E₀₁` elsewhere. -/
def Wb (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (r : Fin k) :
    Matrix (∀ i : {i : Fin k // i = r}, Fin d) (∀ i : {i : Fin k // i = r}, Fin d) ℂ :=
  fun x y => if r = ⟨0, by omega⟩ then
      (if x ⟨r, rfl⟩ = y ⟨r, rfl⟩ ∧ (x ⟨r, rfl⟩ : ℕ) < 2 then 1 else 0)
    else (if (x ⟨r, rfl⟩ : ℕ) = 0 ∧ (y ⟨r, rfl⟩ : ℕ) = 1 then 1 else 0)

lemma sum_unique {k : ℕ} (r : Fin k) (f : (∀ i : {i : Fin k // i = r}, Fin d) → ℂ) :
    ∑ x, f x = ∑ a : Fin d, f (fun _ => a) := by
  refine Fintype.sum_equiv (Equiv.funUnique {i : Fin k // i = r} (Fin d)) _ _ (fun x => ?_)
  congr 1
  funext i
  have : i = ⟨r, rfl⟩ := Subtype.ext i.2
  subst this; rfl

lemma sum_lt_two (hd : 2 ≤ d) : ∑ a : Fin d, (if (a : ℕ) < 2 then (1 : ℂ) else 0) = 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 then (1 : ℂ) else 0) d]
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 + e := ⟨d - 2, by omega⟩
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range e, (if 2 + x < 2 then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
  rw [this, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

lemma qForm_Wb (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (r : Fin k) :
    qForm α (Wb hd k hk r) = if r = ⟨0, by omega⟩ then 2 + 4 * α else 1 := by
  rw [qForm_one (ι := fun _ => Fin d) (⟨r, rfl⟩ : {i : Fin k // i = r}) (fun i => Subtype.ext i.2)]
  by_cases hr : r = ⟨0, by omega⟩
  · rw [if_pos hr]
    have hfro : frobSq (Wb hd k hk r) = 2 := by
      apply Complex.ofReal_injective
      unfold frobSq
      push_cast
      simp only [← Complex.ofReal_pow, hcast]
      rw [sum_unique r]
      have : ∀ a : Fin d, ∑ y, star (Wb hd k hk r (fun _ => a) y) * Wb hd k hk r (fun _ => a) y =
          if (a : ℕ) < 2 then 1 else 0 := by
        intro a
        rw [sum_unique r]
        simp only [Wb, if_pos hr]
        rw [Finset.sum_eq_single a]
        · by_cases ha : (a : ℕ) < 2 <;> simp [ha]
        · intro b _ hb
          have h' : ¬ (a = b ∧ (a : ℕ) < 2) := fun h => hb h.1.symm
          rw [if_neg h']; simp
        · intro h; exact absurd (Finset.mem_univ a) h
      simp only [this]
      rw [sum_lt_two hd]
    have htr : (Wb hd k hk r).trace = 2 := by
      simp only [Matrix.trace, Matrix.diag]
      rw [sum_unique r]
      simp only [Wb, if_pos hr, true_and]
      exact sum_lt_two hd
    rw [hfro, htr]; norm_num; ring
  · rw [if_neg hr]
    have hfro : frobSq (Wb hd k hk r) = 1 := by
      apply Complex.ofReal_injective
      unfold frobSq
      push_cast
      simp only [← Complex.ofReal_pow, hcast]
      rw [sum_unique r]
      have h0 : (0 : ℕ) < d := by omega
      have h1 : (1 : ℕ) < d := by omega
      have : ∀ a : Fin d, ∑ y, star (Wb hd k hk r (fun _ => a) y) * Wb hd k hk r (fun _ => a) y =
          if (a : ℕ) = 0 then 1 else 0 := by
        intro a
        rw [sum_unique r]
        simp only [Wb, if_neg hr]
        rw [Finset.sum_eq_single ⟨1, h1⟩]
        · by_cases ha : (a : ℕ) = 0 <;> simp [ha]
        · intro b _ hb
          have : ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 1) := fun h => hb (Fin.ext h.2)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [this]
      rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp
      · intro b _ hb
        have : ¬ ((b : ℕ) = 0) := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr : (Wb hd k hk r).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag]
      rw [sum_unique r]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Wb, if_neg hr]
      rw [if_neg]; omega
    rw [hfro, htr]; simp

lemma qForm_Wb' (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (r : Fin k)
    (f1 : Fintype {i : Fin k // i = r}) (f2 : DecidableEq {i : Fin k // i = r})
    (f3 : ∀ i : {i : Fin k // i = r}, Fintype (Fin d)) :
    @qForm {i : Fin k // i = r} f1 f2 (fun _ => Fin d) f3 α (Wb hd k hk r) =
      if r = ⟨0, by omega⟩ then 2 + 4 * α else 1 := by
  convert qForm_Wb hd k hk α r

lemma Wten_apply (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (x y : Fin k → Fin d) :
    blockTensor (ι := fun _ : Fin k => Fin d) (fun i : Fin k => i) (Wb hd k hk) x y =
      ∑ a : Fin 2, (if (x ⟨0, by omega⟩ : ℕ) = a ∧ ∀ i, i ≠ ⟨0, by omega⟩ → (x i : ℕ) = 0
          then (1 : ℂ) else 0) *
        (if (y ⟨0, by omega⟩ : ℕ) = a ∧ ∀ i, i ≠ ⟨0, by omega⟩ → (y i : ℕ) = 1 then 1 else 0) := by
  set i0 : Fin k := ⟨0, by omega⟩ with hi0
  have hprod : blockTensor (ι := fun _ : Fin k => Fin d) (fun i : Fin k => i) (Wb hd k hk) x y =
      ∏ r : Fin k, (if r = i0 then (if x r = y r ∧ (x r : ℕ) < 2 then (1 : ℂ) else 0)
        else (if (x r : ℕ) = 0 ∧ (y r : ℕ) = 1 then 1 else 0)) := rfl
  rw [hprod, Fintype.prod_eq_mul_prod_compl i0, if_pos rfl]
  have hrest : ∏ r ∈ ({i0} : Finset (Fin k))ᶜ,
      (if r = i0 then (if x r = y r ∧ (x r : ℕ) < 2 then (1 : ℂ) else 0)
        else (if (x r : ℕ) = 0 ∧ (y r : ℕ) = 1 then 1 else 0)) =
      ∏ r ∈ ({i0} : Finset (Fin k))ᶜ, (if (x r : ℕ) = 0 ∧ (y r : ℕ) = 1 then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have : r ≠ i0 := by simpa using hr
    rw [if_neg this]
  rw [hrest, Finset.prod_boole, Fin.sum_univ_two]
  have hiff : (∀ r ∈ ({i0} : Finset (Fin k))ᶜ, (x r : ℕ) = 0 ∧ (y r : ℕ) = 1) ↔
      ((∀ i, i ≠ i0 → (x i : ℕ) = 0) ∧ ∀ i, i ≠ i0 → (y i : ℕ) = 1) := by
    constructor
    · intro h; exact ⟨fun i hi => (h i (by simpa using hi)).1, fun i hi => (h i (by simpa using hi)).2⟩
    · intro h r hr; have : r ≠ i0 := by simpa using hr
      exact ⟨h.1 r this, h.2 r this⟩
  by_cases hR : (∀ i, i ≠ i0 → (x i : ℕ) = 0) ∧ ∀ i, i ≠ i0 → (y i : ℕ) = 1
  · rw [if_pos (hiff.mpr hR)]
    have hxR : (∀ i, ¬ i = i0 → (x i : ℕ) = 0) := hR.1
    have hyR : (∀ i, ¬ i = i0 → (y i : ℕ) = 1) := hR.2
    simp only [ne_eq, iff_true_intro hxR, iff_true_intro hyR, and_true, mul_one]
    have hx := (x i0).isLt
    have hy := (y i0).isLt
    by_cases h0 : (x i0 : ℕ) = 0
    · by_cases h1 : (y i0 : ℕ) = 0
      · have : x i0 = y i0 := Fin.ext (by omega)
        simp [h0, h1, this]
      · have : x i0 ≠ y i0 := fun h => h1 (by rw [← h]; exact h0)
        simp [h0, h1, this]
    · by_cases h1x : (x i0 : ℕ) = 1
      · by_cases h1 : (y i0 : ℕ) = 1
        · have : x i0 = y i0 := Fin.ext (by omega)
          simp [h1x, h1, this]
        · have : x i0 ≠ y i0 := fun h => h1 (by rw [← h]; exact h1x)
          simp [h1x, h1, this]
      · have : ¬ ((x i0 : ℕ) < 2) := by omega
        simp [h0, h1x, this]
  · rw [if_neg (fun h => hR (hiff.mp h)), mul_zero]
    rcases not_and_or.mp hR with h | h
    · simp [h]
    · simp [h]

lemma Wten_rank (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (blockTensor (ι := fun _ : Fin k => Fin d) (fun i : Fin k => i) (Wb hd k hk)).rank ≤ 2 := by
  have hfac : blockTensor (ι := fun _ : Fin k => Fin d) (fun i : Fin k => i) (Wb hd k hk) =
      (Matrix.of fun (x : Fin k → Fin d) (a : Fin 2) =>
          (if (x ⟨0, by omega⟩ : ℕ) = a ∧ ∀ i, i ≠ ⟨0, by omega⟩ → (x i : ℕ) = 0
          then (1 : ℂ) else 0)) *
      (Matrix.of fun (a : Fin 2) (y : Fin k → Fin d) =>
        (if (y ⟨0, by omega⟩ : ℕ) = a ∧ ∀ i, i ≠ ⟨0, by omega⟩ → (y i : ℕ) = 1 then (1 : ℂ) else 0)) := by
    ext x y
    rw [Wten_apply, Matrix.mul_apply]
    rfl
  rw [hfac]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  have := Matrix.rank_le_card_width (Matrix.of fun (x : Fin k → Fin d) (a : Fin 2) =>
          (if (x ⟨0, by omega⟩ : ℕ) = a ∧ ∀ i, i ≠ ⟨0, by omega⟩ → (x i : ℕ) = 0
          then (1 : ℂ) else 0))
  simpa using this

end witness

end C93aux

open C93aux in
/-- **Corollary 9.3.** For `d ≥ 2`, `k ≥ 2`, `α ∈ [−1, 1]`: if `α ≥ −γ_k` then `ρ^(d)_α` is not
`k`-copy distillable, and if `α < −1/2` it is `k`-copy distillable. -/
theorem solution (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα1 : -1 ≤ α)
    (hα2 : α ≤ 1) :
    (-gamma k ≤ α → ¬ NCopyDistillable (werner d α) k) ∧
      (α < -1 / 2 → NCopyDistillable (werner d α) k) := by
  have h31 := (theorem_3_1 d hd).1 k (by omega) α hα1 hα2
  constructor
  · intro hg
    apply h31.1.mpr
    apply h31.2.mpr
    intro C hC
    rcases le_or_gt 0 α with h0 | h0
    · exact qForm_nonneg_of_nonneg α h0 C
    · have ha0 : 0 ≤ -α := by linarith
      have hγ := (gamma_well_defined k hk).2.1
      have ha1 : -α ≤ 1 / 2 := by linarith [hγ.2]
      have h91 := theorem_9_1 k hk (ι := fun _ => Fin d) (-α) ha0 ha1 C hC
      rw [neg_neg] at h91
      have hp := pPoly_nonneg k hk (-α) ha0 (by linarith)
      have hf : 0 ≤ frobSq C :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      nlinarith [mul_nonneg hp hf]
  · intro hlt
    by_contra hnd
    have hall := h31.2.mp (h31.1.mp hnd)
    have hw := hall (blockTensor (ι := fun _ : Fin k => Fin d) (fun i : Fin k => i)
      (Wb hd k (by omega))) (Wten_rank hd k (by omega))
    rw [proposition_8_2 k (ι := fun _ : Fin k => Fin d) k (fun i : Fin k => i)
      (Wb hd k (by omega)) α] at hw
    simp only [qForm_Wb', Finset.prod_ite_eq', Finset.mem_univ, if_true] at hw
    linarith
