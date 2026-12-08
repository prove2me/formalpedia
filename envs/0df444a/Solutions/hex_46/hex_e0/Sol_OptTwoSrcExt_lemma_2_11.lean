-- Prove2me | solution 1 for OptTwoSrcExt.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:40:06.910318+00:00
-- url     : https://prove2.me/submissions/8c7163df-c101-4792-9d7c-41ddea945b6c

import Mathlib
import Definitions.hex_91.hex_7b.Def_FuzzyExtractors_Hamming_Basic
import Definitions.hex_24.hex_44.Def_LowErrExt_indepPair
import Definitions.hex_29.hex_fd.Def_OptTwoSrcExt_fourier

set_option autoImplicit false

open FuzzyExtractors.Hamming LowErrExt

namespace L211
open OptTwoSrcExt

lemma sign_add (a b : ZMod 2) : signF2 (a + b) = signF2 a * signF2 b := by
  have h : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  unfold signF2
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

lemma sign_zero : signF2 0 = 1 := by simp [signF2]

lemma sign_one : signF2 1 = -1 := by simp [signF2, ZMod.val_one]

lemma dot_add_left {ι : Type*} [Fintype ι] (l l' z : ι → ZMod 2) :
    dotF2 (l + l') z = dotF2 l z + dotF2 l' z := by
  simp [dotF2, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {ι : Type*} [Fintype ι] (l z z' : ι → ZMod 2) :
    dotF2 l (z + z') = dotF2 l z + dotF2 l z' := by
  simp [dotF2, mul_add, Finset.sum_add_distrib]

lemma dot_comm {ι : Type*} [Fintype ι] (l z : ι → ZMod 2) : dotF2 l z = dotF2 z l := by
  simp [dotF2, mul_comm]

lemma dot_zero_left {ι : Type*} [Fintype ι] (z : ι → ZMod 2) : dotF2 0 z = 0 := by
  simp [dotF2]

lemma dot_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (z : ι → ZMod 2) :
    dotF2 (Pi.single i 1) z = z i := by
  simp [dotF2, Pi.single_apply, ite_mul]

lemma char_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2) :
    ∑ l : ι → ZMod 2, signF2 (dotF2 l w) =
      if w = 0 then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    simp [dot_comm _ (0 : ι → ZMod 2), dot_zero_left, sign_zero]
  · have : ∃ i, w i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    have h1 : w i = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this _ hi
    have e := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))
      (fun l : ι → ZMod 2 => signF2 (dotF2 l w))
    have e2 : ∑ l : ι → ZMod 2, signF2 (dotF2 (l + Pi.single i 1) w) =
        - ∑ l : ι → ZMod 2, signF2 (dotF2 l w) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [dot_add_left, sign_add, dot_single, h1, sign_one]; ring
    have e3 : ∑ l : ι → ZMod 2, signF2 (dotF2 l w) = - ∑ l : ι → ZMod 2, signF2 (dotF2 l w) := by
      rw [← e2]; exact e.symm
    linarith

lemma add_eq_zero_iff' {ι : Type*} (z z' : ι → ZMod 2) : z + z' = 0 ↔ z = z' := by
  have : -z' = z' := by funext i; simp [ZMod.neg_eq_self_mod_two]
  rw [add_eq_zero_iff_eq_neg, this]

lemma orth1 {ι : Type*} [Fintype ι] [DecidableEq ι] (z z' : ι → ZMod 2) :
    ∑ l : ι → ZMod 2, signF2 (dotF2 l z) * signF2 (dotF2 l z') =
      if z = z' then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  have : ∀ l : ι → ZMod 2, signF2 (dotF2 l z) * signF2 (dotF2 l z') = signF2 (dotF2 l (z + z')) := by
    intro l; rw [dot_add_right, sign_add]
  simp only [this]
  rw [char_sum]
  simp only [add_eq_zero_iff']

lemma parseval {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] (χ : L → G → ℝ) (N : ℝ)
    (orth : ∀ z z', ∑ l, χ l z * χ l z' = if z = z' then N else 0) (d : G → ℝ) :
    ∑ l, (∑ z, d z * χ l z) ^ 2 = N * ∑ z, d z ^ 2 := by
  calc ∑ l, (∑ z, d z * χ l z) ^ 2 = ∑ l, ∑ z, ∑ z', d z * d z' * (χ l z * χ l z') := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = ∑ z, ∑ z', d z * d z' * ∑ l, χ l z * χ l z' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => by rw [Finset.mul_sum]
    _ = N * ∑ z, d z ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

lemma l1_le {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] (χ : L → G → ℝ)
    (orth : ∀ z z', ∑ l, χ l z * χ l z' = if z = z' then (Fintype.card G : ℝ) else 0)
    (d : G → ℝ) :
    ∑ z, |d z| ≤ Real.sqrt (∑ l, (∑ z, d z * χ l z) ^ 2) := by
  rw [parseval χ _ orth d]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G)) (f := fun z => |d z|)
  simpa [sq_abs] using this

lemma sd_le {G L : Type*} [Fintype G] [Fintype L] [DecidableEq G] (χ : L → G → ℝ)
    (orth : ∀ z z', ∑ l, χ l z * χ l z' = if z = z' then (Fintype.card G : ℝ) else 0)
    (P Q : PMF G) :
    statDist P Q ≤ 1 / 2 * Real.sqrt
      (∑ l, ((∑ z, (P z).toReal * χ l z) - ∑ z, (Q z).toReal * χ l z) ^ 2) := by
  unfold statDist
  rw [tsum_fintype]
  have h := l1_le χ orth (fun z => (P z).toReal - (Q z).toReal)
  have e : ∀ l, ∑ z, ((P z).toReal - (Q z).toReal) * χ l z =
      (∑ z, (P z).toReal * χ l z) - ∑ z, (Q z).toReal * χ l z := by
    intro l; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp only [e] at h
  linarith

lemma pmf_sum {G : Type*} [Fintype G] (P : PMF G) : ∑ z, (P z).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun z _ => P.apply_ne_top z), h]
  rfl

lemma fourier_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (P : PMF (ι → ZMod 2)) (l : ι → ZMod 2) :
    OptTwoSrcExt.fourier P l = ∑ z, (P z).toReal * signF2 (dotF2 l z) := by
  unfold OptTwoSrcExt.fourier; rw [tsum_fintype]

lemma fourier_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (P : PMF (ι → ZMod 2)) : OptTwoSrcExt.fourier P 0 = 1 := by
  rw [fourier_eq]; simp [dot_zero_left, sign_zero, pmf_sum]

lemma fourier_unif {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → ZMod 2) :
    OptTwoSrcExt.fourier (PMF.uniformOfFintype (ι → ZMod 2)) l = if l = 0 then 1 else 0 := by
  rw [fourier_eq]
  have : ∀ z : ι → ZMod 2, ((PMF.uniformOfFintype (ι → ZMod 2)) z).toReal * signF2 (dotF2 l z) =
      (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ * signF2 (dotF2 z l) := by
    intro z; rw [dot_comm]; simp [PMF.uniformOfFintype_apply]
  simp only [this]
  rw [← Finset.mul_sum, char_sum]
  split_ifs with h
  · have : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := by positivity
    exact inv_mul_cancel₀ this
  · simp

lemma indep_apply {α β : Type*} [Fintype α] [Fintype β] (X : PMF α) (Y : PMF β) (x : α) (y : β) :
    indepPair X Y (x, y) = X x * Y y := by
  classical
  unfold indepPair
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp
    · intro y' _ h; simp [h.symm]
    · simp
  · intro x' _ h
    rw [PMF.map_apply, tsum_fintype]
    simp [h.symm]
  · simp

lemma snd_apply {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) (y : β) :
    ((P.map Prod.snd) y).toReal = ∑ x, (P (x, y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ENNReal.toReal_sum (fun x _ => P.apply_ne_top _)

def chiP {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (x : (ι → ZMod 2) × (κ → ZMod 2)) (z : (ι → ZMod 2) × (κ → ZMod 2)) : ℝ :=
  signF2 (dotF2 x.1 z.1 + dotF2 x.2 z.2)

lemma orthP {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (z z' : (ι → ZMod 2) × (κ → ZMod 2)) :
    ∑ x : (ι → ZMod 2) × (κ → ZMod 2), chiP x z * chiP x z' =
      if z = z' then (Fintype.card ((ι → ZMod 2) × (κ → ZMod 2)) : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  have : ∀ (l : ι → ZMod 2) (m : κ → ZMod 2), chiP (l, m) z * chiP (l, m) z' =
      (signF2 (dotF2 l z.1) * signF2 (dotF2 l z'.1)) *
        (signF2 (dotF2 m z.2) * signF2 (dotF2 m z'.2)) := by
    intro l m; simp only [chiP, sign_add]; ring
  simp only [this]
  rw [← Finset.sum_mul_sum, orth1, orth1, Fintype.card_prod]
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := z'
  simp only [Prod.mk.injEq]
  by_cases h1 : z1 = w1 <;> by_cases h2 : z2 = w2 <;> simp [h1, h2]

lemma fourierPair_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : PMF ((ι → ZMod 2) × (κ → ZMod 2))) (l : ι → ZMod 2) (m : κ → ZMod 2) :
    fourierPair P l m = ∑ z, (P z).toReal * chiP (l, m) z := by
  unfold fourierPair; rw [tsum_fintype]; rfl

lemma ideal_coeff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : PMF ((ι → ZMod 2) × (κ → ZMod 2))) (l : ι → ZMod 2) (m : κ → ZMod 2) :
    ∑ z, ((indepPair (PMF.uniformOfFintype (ι → ZMod 2)) (P.map Prod.snd)) z).toReal *
        chiP (l, m) z =
      if l = 0 then ∑ z, (P z).toReal * chiP (l, m) z else 0 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (z1 : ι → ZMod 2) (z2 : κ → ZMod 2),
      ((indepPair (PMF.uniformOfFintype (ι → ZMod 2)) (P.map Prod.snd)) (z1, z2)).toReal *
        chiP (l, m) (z1, z2) =
      ((Fintype.card (ι → ZMod 2) : ℝ)⁻¹ * signF2 (dotF2 z1 l)) *
        (((P.map Prod.snd) z2).toReal * signF2 (dotF2 m z2)) := by
    intro z1 z2
    rw [indep_apply, ENNReal.toReal_mul, dot_comm z1 l]
    simp only [chiP, sign_add, PMF.uniformOfFintype_apply]
    simp
    ring
  simp only [h1]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, char_sum]
  split_ifs with h
  · subst h
    have : (Fintype.card (ι → ZMod 2) : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ this, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z2 _ => ?_
    rw [snd_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    simp [chiP, dot_zero_left]
  · simp

end L211

open L211 in
open OptTwoSrcExt in
theorem solution (m : ℕ) :
    (∀ P Q : PMF (Fin m → ZMod 2),
      statDist P Q ≤ 1 / 2 * Real.sqrt (∑ l : Fin m → ZMod 2, (OptTwoSrcExt.fourier P l - OptTwoSrcExt.fourier Q l) ^ 2)) ∧
    (∀ (P : PMF (Fin m → ZMod 2)) (β : ℝ), 0 ≤ β →
      (∀ l : Fin m → ZMod 2, l ≠ 0 → |OptTwoSrcExt.fourier P l| ≤ β) →
        statDist P (PMF.uniformOfFintype (Fin m → ZMod 2)) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * β / 2) ∧
    (∀ (a v : ℕ) (P : PMF ((Fin a → ZMod 2) × (Fin v → ZMod 2))),
      statDist P (indepPair (PMF.uniformOfFintype (Fin a → ZMod 2)) (P.map Prod.snd)) ≤
        1 / 2 * Real.sqrt (∑ l : Fin a → ZMod 2, ∑ μ : Fin v → ZMod 2,
          if l = 0 then 0 else fourierPair P l μ ^ 2)) := by
  have c1 : ∀ P Q : PMF (Fin m → ZMod 2),
      statDist P Q ≤ 1 / 2 * Real.sqrt (∑ l : Fin m → ZMod 2, (OptTwoSrcExt.fourier P l - OptTwoSrcExt.fourier Q l) ^ 2) := by
    intro P Q
    have := sd_le (fun (l z : Fin m → ZMod 2) => signF2 (dotF2 l z)) (fun z z' => orth1 z z') P Q
    simpa only [fourier_eq] using this
  refine ⟨c1, ?_, ?_⟩
  · intro P β hβ hb
    refine (c1 P _).trans ?_
    have hs : ∑ l : Fin m → ZMod 2,
        (OptTwoSrcExt.fourier P l - OptTwoSrcExt.fourier (PMF.uniformOfFintype (Fin m → ZMod 2)) l) ^ 2 ≤
        (2 : ℝ) ^ m * β ^ 2 := by
      have hc : ((2 : ℝ) ^ m) = (Fintype.card (Fin m → ZMod 2) : ℝ) := by
        simp [ZMod.card]
      rw [hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [fourier_unif]
      by_cases h : l = 0
      · subst h; rw [L211.fourier_zero]; simp; positivity
      · rw [if_neg h, sub_zero, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb l h) 2
    have hy : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) * β := by positivity
    have hsq : ((2 : ℝ) ^ ((m : ℝ) / 2) * β) ^ 2 = (2 : ℝ) ^ m * β ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      have : (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = m := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have : Real.sqrt (∑ l : Fin m → ZMod 2,
        (OptTwoSrcExt.fourier P l - OptTwoSrcExt.fourier (PMF.uniformOfFintype (Fin m → ZMod 2)) l) ^ 2) ≤
        (2 : ℝ) ^ ((m : ℝ) / 2) * β := by
      rw [Real.sqrt_le_iff]
      exact ⟨hy, by rw [hsq]; exact hs⟩
    linarith
  · intro a v P
    have h := sd_le (chiP (ι := Fin a) (κ := Fin v)) (fun z z' => orthP z z') P
      (indepPair (PMF.uniformOfFintype (Fin a → ZMod 2)) (P.map Prod.snd))
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [ideal_coeff, ← fourierPair_eq]
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl]
