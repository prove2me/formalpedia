-- Prove2me | solution 1 for RealQT.proposition_B_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:55:48.46867+00:00
-- url     : https://prove2.me/submissions/eaa81bd3-31e3-4e32-9ae5-53bc18729368

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-- The weight `w(v) = ∑ₖ vₖ`. -/
private def wt {n : ℕ} (v : Fin n → Fin 2) : ℕ := ∑ k, (v k : ℕ)

/-- Coefficient of `J^{v₁} ⊗ ⋯ ⊗ J^{vₙ}` in `Ī⁽ⁿ⁾`. -/
private noncomputable def cI (n : ℕ) (v : Fin n → Fin 2) : ℝ :=
  if Even (wt v) then (1 / 2 ^ (n - 1) : ℝ) * (-1) ^ (wt v / 2) else 0

/-- Coefficient of `J^{v₁} ⊗ ⋯ ⊗ J^{vₙ}` in `J̄⁽ⁿ⁾`. -/
private noncomputable def cJ (n : ℕ) (v : Fin n → Fin 2) : ℝ :=
  if Odd (wt v) then (1 / 2 ^ (n - 1) : ℝ) * (-1) ^ ((wt v - 1) / 2) else 0

/-- The entry of `J^{v₁} ⊗ ⋯ ⊗ J^{vₙ}`. -/
private def mon {n : ℕ} (v : Fin n → Fin 2) (x y : Fin n → Fin 2) : ℝ :=
  ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)

private lemma Ibar_succ_succ (m : ℕ) (x y : Fin (m + 2) → Fin 2) :
    Ibar (m + 2) x y = (1 / 2 : ℝ) *
      (Ibar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
        Jbar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl

private lemma Jbar_succ_succ (m : ℕ) (x y : Fin (m + 2) → Fin 2) :
    Jbar (m + 2) x y = (1 / 2 : ℝ) *
      (Jbar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
        Ibar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl

private lemma wt_snoc {m : ℕ} (u : Fin m → Fin 2) (b : Fin 2) :
    wt (Fin.snoc u b : Fin (m + 1) → Fin 2) = wt u + (b : ℕ) := by
  simp [wt, Fin.sum_univ_castSucc]

private lemma mon_snoc {m : ℕ} (u : Fin m → Fin 2) (b : Fin 2) (x y : Fin (m + 1) → Fin 2) :
    mon (Fin.snoc u b : Fin (m + 1) → Fin 2) x y =
      mon u (Fin.init x) (Fin.init y) * (J2 ^ (b : ℕ)) (x (Fin.last _)) (y (Fin.last _)) := by
  simp [mon, Fin.prod_univ_castSucc, Fin.init]

/-- Splitting a sum over `{0,1}^{m+1}` along the last coordinate. -/
private lemma sum_snoc {m : ℕ} (F : (Fin (m + 1) → Fin 2) → ℝ) :
    ∑ v, F v = ∑ u : Fin m → Fin 2, F (Fin.snoc u 0) + ∑ u : Fin m → Fin 2, F (Fin.snoc u 1) := by
  rw [← (Fin.snocEquiv (fun _ => Fin 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private lemma neg_one_pow_odd_succ (w : ℕ) (hw : Odd w) :
    (-1 : ℝ) ^ ((w + 1) / 2) = -(-1) ^ ((w - 1) / 2) := by
  obtain ⟨a, rfl⟩ := hw
  have h1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  have h2 : (2 * a + 1 - 1) / 2 = a := by omega
  rw [h1, h2, pow_succ]
  ring

private lemma entries (m : ℕ) :
    ∀ x y : Fin (m + 1) → Fin 2,
      Ibar (m + 1) x y = ∑ v, cI (m + 1) v * mon v x y ∧
      Jbar (m + 1) x y = ∑ v, cJ (m + 1) v * mon v x y := by
  have hI2 : I2 = 1 := rfl
  induction m with
  | zero =>
    intro x y
    show Ibar 1 x y = ∑ v, cI 1 v * mon v x y ∧ Jbar 1 x y = ∑ v, cJ 1 v * mon v x y
    have hI : Ibar 1 x y = (1 : Matrix (Fin 2) (Fin 2) ℝ) (x 0) (y 0) := rfl
    have hJ : Jbar 1 x y = J2 (x 0) (y 0) := rfl
    rw [hI, hJ, sum_snoc (fun v => cI 1 v * mon v x y), sum_snoc (fun v => cJ 1 v * mon v x y),
      Fintype.sum_unique, Fintype.sum_unique]
    have hw0 : ∀ u : Fin 0 → Fin 2, wt u = 0 := fun u => by simp [wt]
    have hm0 : ∀ u : Fin 0 → Fin 2, mon u (Fin.init x) (Fin.init y) = 1 := fun u => by simp [mon]
    have hl : (Fin.last 0 : Fin 1) = 0 := rfl
    simp only [cI, cJ, wt_snoc, hw0, mon_snoc, hm0, hl, Fin.val_zero, Fin.val_one]
    norm_num
  | succ m ih =>
    intro x y
    show Ibar (m + 2) x y = ∑ v, cI (m + 2) v * mon v x y ∧
      Jbar (m + 2) x y = ∑ v, cJ (m + 2) v * mon v x y
    obtain ⟨ihI, ihJ⟩ := ih (Fin.init x) (Fin.init y)
    rw [Ibar_succ_succ, Jbar_succ_succ, ihI, ihJ,
      sum_snoc (fun v => cI (m + 2) v * mon v x y), sum_snoc (fun v => cJ (m + 2) v * mon v x y)]
    have hpow : (1 / 2 ^ (m + 2 - 1) : ℝ) = 1 / 2 * (1 / 2 ^ (m + 1 - 1)) := by
      have e1 : m + 2 - 1 = m + 1 := by omega
      have e2 : m + 1 - 1 = m := by omega
      rw [e1, e2, pow_succ]
      ring
    have h0I : ∀ u : Fin (m + 1) → Fin 2,
        cI (m + 2) (Fin.snoc u 0) = 1 / 2 * cI (m + 1) u := by
      intro u
      simp only [cI, wt_snoc, Fin.val_zero, add_zero, hpow]
      split_ifs <;> ring
    have h1I : ∀ u : Fin (m + 1) → Fin 2,
        cI (m + 2) (Fin.snoc u 1) = -(1 / 2 * cJ (m + 1) u) := by
      intro u
      simp only [cI, cJ, wt_snoc, Fin.val_one, hpow]
      by_cases hw : Even (wt u)
      · have hw' : ¬ Even (wt u + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hw
        have hw'' : ¬ Odd (wt u) := Nat.not_odd_iff_even.mpr hw
        rw [if_neg hw', if_neg hw'']
        ring
      · have hodd : Odd (wt u) := Nat.not_even_iff_odd.mp hw
        have hw' : Even (wt u + 1) := by rw [Nat.even_add_one]; exact hw
        rw [if_pos hw', if_pos hodd, neg_one_pow_odd_succ _ hodd]
        ring
    have h0J : ∀ u : Fin (m + 1) → Fin 2,
        cJ (m + 2) (Fin.snoc u 0) = 1 / 2 * cJ (m + 1) u := by
      intro u
      simp only [cJ, wt_snoc, Fin.val_zero, add_zero, hpow]
      split_ifs <;> ring
    have h1J : ∀ u : Fin (m + 1) → Fin 2,
        cJ (m + 2) (Fin.snoc u 1) = 1 / 2 * cI (m + 1) u := by
      intro u
      simp only [cI, cJ, wt_snoc, Fin.val_one, hpow, Nat.add_sub_cancel]
      by_cases hw : Even (wt u)
      · have hw' : Odd (wt u + 1) := Even.add_one hw
        rw [if_pos hw', if_pos hw]
        ring
      · have hw' : ¬ Odd (wt u + 1) := by
          rw [Nat.odd_add_one]; exact not_not.mpr (Nat.not_even_iff_odd.mp hw)
        rw [if_neg hw', if_neg hw]
        ring
    simp only [h0I, h1I, h0J, h1J, mon_snoc, Fin.val_zero, Fin.val_one, pow_zero, pow_one, hI2]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    constructor <;> apply Finset.sum_congr rfl <;> intro u _ <;> ring

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    Ibar n = ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 => Even (∑ k, (v k : ℕ))),
        ((1 / 2 ^ (n - 1) : ℝ) * (-1) ^ ((∑ k, (v k : ℕ)) / 2)) •
          Matrix.of (fun x y : Fin n → Fin 2 => ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)) ∧
    Jbar n = ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 => Odd (∑ k, (v k : ℕ))),
        ((1 / 2 ^ (n - 1) : ℝ) * (-1) ^ ((∑ k, (v k : ℕ) - 1) / 2)) •
          Matrix.of (fun x y : Fin n → Fin 2 => ∏ k, (J2 ^ (v k : ℕ)) (x k) (y k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · ext x y
    rw [(entries m x y).1, Matrix.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    have hwt : (∑ k, (v k : ℕ)) = wt v := rfl
    rw [hwt]
    unfold cI mon
    split_ifs <;> simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, zero_mul]
  · ext x y
    rw [(entries m x y).2, Matrix.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    have hwt : (∑ k, (v k : ℕ)) = wt v := rfl
    rw [hwt]
    unfold cJ mon
    split_ifs <;> simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, zero_mul]
