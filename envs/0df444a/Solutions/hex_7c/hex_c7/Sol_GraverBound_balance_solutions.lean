-- Prove2me | solution 1 for GraverBound.balance_solutions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:48.636727+00:00
-- url     : https://prove2.me/submissions/a98aeebc-f04a-423c-8aaf-21256b267d3e

import Mathlib
section
open Matrix
namespace FourBlockIP.FPT.L5
def Conf {τ : Type*} (y x : τ → ℤ) : Prop := ∀ j, 0 ≤ y j * x j ∧ |y j| ≤ |x j|
def GraverDecomp {ρ τ : Type*} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) : Prop :=
  ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
    (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conf g x ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = x
def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x
def lcmUpTo (K : ℕ) : ℕ := (Finset.Icc 1 K).lcm id
def kbar (r U : ℕ) : ℕ := (2 * (4 * r + 1) * U + 1) ^ r
def Mprime (K : ℕ) : ℕ := K * lcmUpTo K
end FourBlockIP.FPT.L5
end
section
open Matrix
namespace FourBlockIP.FPT.L5
namespace K4
theorem abs_pair_le (e1 e2 δ : ℤ) (h : (0 ≤ δ ∧ δ ≤ e2 - e1) ∨ (e2 - e1 ≤ δ ∧ δ ≤ 0)) :
    |e1 + δ| + |e2 - δ| ≤ |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem abs_pair_lt (e1 e2 δ : ℤ) (he1 : e1 < 0) (he2 : 0 < e2) (hδ : 0 < δ)
    (hδ2 : δ < e2 - e1) :
    |e1 + δ| + |e2 - δ| < |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem conf_between (g x : ℤ) (h1 : 0 ≤ g * x) (h2 : |g| ≤ |x|) :
    (0 ≤ g ∧ g ≤ x) ∨ (x ≤ g ∧ g ≤ 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    have : g ≤ 0 := by
      by_contra hg; push Not at hg
      have := mul_neg_of_pos_of_neg hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  · subst hx; simp at h2; omega
  · left
    have : 0 ≤ g := by
      by_contra hg; push Not at hg
      have := mul_neg_of_neg_of_pos hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
theorem list_sum_apply {τ : Type} (gs : List (τ → ℤ)) (t : τ) :
    gs.sum t = (gs.map (fun g => g t)).sum := by
  induction gs with
  | nil => simp
  | cons a l ih => simp [ih]
theorem exists_pos_of_sum_pos {τ : Type} (gs : List (τ → ℤ)) (t : τ) (h : 0 < gs.sum t) :
    ∃ g ∈ gs, 0 < g t := by
  by_contra hc
  push Not at hc
  have : gs.sum t ≤ 0 := by
    clear h
    induction gs with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, Pi.add_apply]
      have h1 := hc a (List.mem_cons_self)
      have h2 := ih (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      linarith
  omega
theorem balance_aux {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ)
    (hA : GraverDecomp A U) (k : ℕ) (c : ρ → ℤ) (S : τ → ℤ) :
    ∀ (n : ℕ) (zs : Fin k → τ → ℤ), (∑ j, ∑ t, |(k : ℤ) * zs j t - S t|).toNat = n →
      (∀ j, A *ᵥ zs j = c) → ∑ j, zs j = S →
      ∃ zs' : Fin k → τ → ℤ, (∀ j, A *ᵥ zs' j = c) ∧ ∑ j, zs' j = S ∧
        (∀ j t, |(k : ℤ) * zs' j t - S t| ≤ (k : ℤ) * U) ∧
        (∀ t (lo : ℤ), (∀ i, lo ≤ zs i t) → ∀ j, lo ≤ zs' j t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro zs hn hc hS
  by_cases hgood : ∀ j t, |(k : ℤ) * zs j t - S t| ≤ (k : ℤ) * U
  · exact ⟨zs, hc, hS, hgood, fun t lo h j => h j⟩
  push Not at hgood
  obtain ⟨j0, t0, hbad⟩ := hgood
  have hkpos : 0 < k := Fin.pos j0
  set e : Fin k → τ → ℤ := fun j t => (k : ℤ) * zs j t - S t with he
  have hSt : ∀ t, ∑ j, zs j t = S t := by
    intro t; rw [← hS, Finset.sum_apply]
  have hesum : ∑ j, e j t0 = 0 := by
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hSt, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hU0 : (0 : ℤ) ≤ (k : ℤ) * U := by positivity
  obtain ⟨j1, j2, h1, h2, hgap⟩ : ∃ j1 j2, e j1 t0 < 0 ∧ 0 < e j2 t0 ∧
      (k : ℤ) * U < e j2 t0 - e j1 t0 := by
    rcases abs_cases (e j0 t0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · 
      have hpos : (k : ℤ) * U < e j0 t0 := by
        have : |(k : ℤ) * zs j0 t0 - S t0| = e j0 t0 := ha
        linarith
      obtain ⟨j1, hj1⟩ : ∃ j1, e j1 t0 < 0 := by
        by_contra hc'
        push Not at hc'
        have : (0 : ℤ) < ∑ j, e j t0 :=
          Finset.sum_pos' (fun j _ => hc' j) ⟨j0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨j1, j0, hj1, by linarith, by linarith⟩
    · have hneg : e j0 t0 < -((k : ℤ) * U) := by
        have : |(k : ℤ) * zs j0 t0 - S t0| = -e j0 t0 := ha
        linarith
      obtain ⟨j2, hj2⟩ : ∃ j2, 0 < e j2 t0 := by
        by_contra hc'
        push Not at hc'
        have : ∑ j, e j t0 < 0 :=
          Finset.sum_neg' (fun j _ => hc' j) ⟨j0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨j0, j2, by linarith, hj2, by linarith⟩
  have hj12 : j1 ≠ j2 := by intro h; subst h; linarith
  set x : τ → ℤ := zs j2 - zs j1 with hx
  have hAx : A *ᵥ x = 0 := by
    rw [hx, Matrix.mulVec_sub, hc, hc, sub_self]
  obtain ⟨gs, hgs, hgsum⟩ := hA x hAx
  have hxt0 : 0 < x t0 := by
    have : e j2 t0 - e j1 t0 = (k : ℤ) * x t0 := by
      simp only [he, hx, Pi.sub_apply]; ring
    have hk : (0 : ℤ) < k := by exact_mod_cast hkpos
    nlinarith
  obtain ⟨g, hg, hgt0⟩ := exists_pos_of_sum_pos gs t0 (by rw [hgsum]; exact hxt0)
  obtain ⟨hAg, hconf, hgU⟩ := hgs g hg
  set zs' : Fin k → τ → ℤ := fun j => zs j + (if j = j1 then g else 0) - (if j = j2 then g else 0)
    with hzs'
  have hz1 : ∀ t, zs' j1 t = zs j1 t + g t := by
    intro t; simp [hzs', hj12]
  have hz2 : ∀ t, zs' j2 t = zs j2 t - g t := by
    intro t; simp [hzs', hj12.symm]
  have hzo : ∀ j, j ≠ j1 → j ≠ j2 → zs' j = zs j := by
    intro j h1 h2; simp [hzs', h1, h2]
  have hc' : ∀ j, A *ᵥ zs' j = c := by
    intro j
    simp only [hzs']
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, hc]
    split_ifs <;> simp [hAg]
  have hS' : ∑ j, zs' j = S := by
    simp only [hzs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hS]
    abel
  have hbet : ∀ t, (0 ≤ g t ∧ g t ≤ x t) ∨ (x t ≤ g t ∧ g t ≤ 0) :=
    fun t => conf_between (g t) (x t) (hconf t).1 (hconf t).2
  have hk0 : (0 : ℤ) ≤ k := by positivity
  set φ : (Fin k → τ → ℤ) → Fin k → ℤ := fun w j => ∑ t, |(k : ℤ) * w j t - S t| with hφ
  have hpair : φ zs' j1 + φ zs' j2 < φ zs j1 + φ zs j2 := by
    simp only [hφ, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro t _
      rw [hz1, hz2]
      have := abs_pair_le (e j1 t) (e j2 t) ((k : ℤ) * g t) (by
        have hd : e j2 t - e j1 t = (k : ℤ) * x t := by
          simp only [he, hx, Pi.sub_apply]; ring
        rw [hd]
        rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
        · left; exact ⟨mul_nonneg hk0 a, mul_le_mul_of_nonneg_left b hk0⟩
        · right; exact ⟨mul_le_mul_of_nonneg_left a hk0, mul_nonpos_of_nonneg_of_nonpos hk0 b⟩)
      simp only [he] at this
      have e1 : (k : ℤ) * (zs j1 t + g t) - S t = (k : ℤ) * zs j1 t - S t + (k : ℤ) * g t := by ring
      have e2 : (k : ℤ) * (zs j2 t - g t) - S t = (k : ℤ) * zs j2 t - S t - (k : ℤ) * g t := by ring
      rw [e1, e2]; exact this
    · refine ⟨t0, Finset.mem_univ _, ?_⟩
      rw [hz1, hz2]
      have hk : (0 : ℤ) < k := by exact_mod_cast hkpos
      have hgle : g t0 ≤ U := le_trans (le_abs_self _) (hgU t0)
      have := abs_pair_lt (e j1 t0) (e j2 t0) ((k : ℤ) * g t0) h1 h2 (mul_pos hk hgt0)
        (by
          have : (k : ℤ) * g t0 ≤ (k : ℤ) * U := mul_le_mul_of_nonneg_left hgle hk0
          linarith)
      simp only [he] at this
      have e1 : (k : ℤ) * (zs j1 t0 + g t0) - S t0 = (k : ℤ) * zs j1 t0 - S t0 + (k : ℤ) * g t0 := by ring
      have e2 : (k : ℤ) * (zs j2 t0 - g t0) - S t0 = (k : ℤ) * zs j2 t0 - S t0 - (k : ℤ) * g t0 := by ring
      rw [e1, e2]; exact this
  have hdiff : ∑ j, (φ zs' j - φ zs j) = (φ zs' j1 - φ zs j1) + (φ zs' j2 - φ zs j2) := by
    apply Fintype.sum_eq_add j1 j2 hj12
    intro j ⟨h1, h2⟩
    show (∑ t, |(k:ℤ) * zs' j t - S t|) - ∑ t, |(k:ℤ) * zs j t - S t| = 0
    rw [hzo j h1 h2]; ring
  have hlt : ∑ j, φ zs' j < ∑ j, φ zs j := by
    have : ∑ j, φ zs' j - ∑ j, φ zs j < 0 := by
      rw [← Finset.sum_sub_distrib, hdiff]; linarith
    linarith
  have hnn : 0 ≤ ∑ j, φ zs' j := by
    apply Finset.sum_nonneg; intro j _; apply Finset.sum_nonneg; intro t _; exact abs_nonneg _
  have hlt' : (∑ j, ∑ t, |(k : ℤ) * zs' j t - S t|).toNat < n := by
    rw [← hn]
    have hh : ∑ j, φ zs' j = ∑ j, ∑ t, |(k : ℤ) * zs' j t - S t| := rfl
    have hh2 : ∑ j, φ zs j = ∑ j, ∑ t, |(k : ℤ) * zs j t - S t| := rfl
    rw [← hh, ← hh2]
    omega
  obtain ⟨zs'', h1'', h2'', h3'', h4''⟩ := ih _ hlt' zs' rfl hc' hS'
  refine ⟨zs'', h1'', h2'', h3'', ?_⟩
  intro t lo hlo
  apply h4'' t lo
  intro j
  by_cases hja : j = j1
  · subst hja
    rw [hz1]
    rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
    · have := hlo j; linarith
    · have := hlo j2; simp only [hx, Pi.sub_apply] at a; linarith
  · by_cases hjb : j = j2
    · subst hjb
      rw [hz2]
      rcases hbet t with ⟨a, b⟩ | ⟨a, b⟩
      · have := hlo j1; simp only [hx, Pi.sub_apply] at b; linarith
      · have := hlo j; linarith
    · rw [hzo j hja hjb]; exact hlo j
end K4
theorem balance {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ) (hA : GraverDecomp A U)
    (k : ℕ) (ys : Fin k → τ → ℤ) (c : ρ → ℤ) (hc : ∀ j, A *ᵥ ys j = c) :
    ∃ ys' : Fin k → τ → ℤ, (∀ j, A *ᵥ ys' j = c) ∧ ∑ j, ys' j = ∑ j, ys j ∧
      (∀ j t, |(k : ℤ) * ys' j t - ∑ i, ys i t| ≤ (k : ℤ) * U) ∧
      (∀ t (lo : ℤ), (∀ i, lo ≤ ys i t) → ∀ j, lo ≤ ys' j t) := by
  obtain ⟨ys', h1, h2, h3, h4⟩ :=
    K4.balance_aux A U hA k c (∑ i, ys i) _ ys rfl hc rfl
  refine ⟨ys', h1, h2, ?_, h4⟩
  intro j t
  have := h3 j t
  rwa [Finset.sum_apply] at this
end FourBlockIP.FPT.L5
end
open Matrix in
theorem solution {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (U : ℕ)
    (hA : ∀ x : τ → ℤ, A *ᵥ x = 0 → ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * x j ∧ |g j| ≤ |x j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧
        gs.sum = x)
    (k : ℕ) (ys : Fin k → τ → ℤ) (c : ρ → ℤ) (hc : ∀ j, A *ᵥ ys j = c) :
    ∃ ys' : Fin k → τ → ℤ, (∀ j, A *ᵥ ys' j = c) ∧ ∑ j, ys' j = ∑ j, ys j ∧
      (∀ j t, |(k : ℤ) * ys' j t - ∑ i, ys i t| ≤ (k : ℤ) * U) ∧
      (∀ t (lo : ℤ), (∀ i, lo ≤ ys i t) → ∀ j, lo ≤ ys' j t) :=
  FourBlockIP.FPT.L5.balance A U hA k ys c hc
