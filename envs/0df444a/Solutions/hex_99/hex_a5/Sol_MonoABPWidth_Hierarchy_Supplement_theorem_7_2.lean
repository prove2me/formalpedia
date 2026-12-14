-- Prove2me | solution 1 for MonoABPWidth.Hierarchy.Supplement.theorem_7_2
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T15:31:18.586159+00:00
-- url     : https://prove2.me/submissions/808895cc-4414-45ab-9b1c-8778f459551e

import Definitions.hex_9a.hex_2b.Def_MonoABPWidth_Hierarchy_Supplement_weights

open scoped BigOperators ENNReal

open MonoABPWidth.Hierarchy
open MonoABPWidth.Hierarchy.Supplement

namespace P2M_99a53031

open MvPolynomial
open scoped Pointwise

noncomputable section

/-- The two exponent vectors `x^3` and `y^2`. -/
def S0 : Finset (Fin 2 →₀ ℕ) := {Finsupp.single 0 3, Finsupp.single 1 2}

lemma s0_mem : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ∈ S0 := by simp [S0]
lemma s1_mem : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ∈ S0 := by simp [S0]

open Classical in
/-- The weight: `2` on polynomials with support exactly `{x^3, y^2}`, `0` on `0`, `1` otherwise. -/
def wt (q : MvPolynomial (Fin 2) ℝ) : NNReal :=
  if q.support = S0 then 2 else if q = 0 then 0 else 1

lemma wt_le_two (q : MvPolynomial (Fin 2) ℝ) : wt q ≤ 2 := by
  unfold wt; split_ifs <;> norm_num

lemma one_le_wt {q : MvPolynomial (Fin 2) ℝ} (hq : q ≠ 0) : 1 ≤ wt q := by
  unfold wt; split_ifs <;> simp_all

lemma wt_le_one {q : MvPolynomial (Fin 2) ℝ} (hq : q.support ≠ S0) : wt q ≤ 1 := by
  unfold wt; split_ifs <;> simp_all

lemma wt_eq_two {q : MvPolynomial (Fin 2) ℝ} (hq : q.support = S0) : wt q = 2 := by
  unfold wt; simp [hq]

lemma wt_zero : wt 0 = 0 := by
  have h0 : (0 : MvPolynomial (Fin 2) ℝ).support ≠ S0 := by
    intro h
    have := s0_mem
    rw [← h] at this
    simp at this
  unfold wt
  rw [if_neg h0, if_pos rfl]

lemma mem_support_mul_of_monotone {q r : MvPolynomial (Fin 2) ℝ}
    (hq : MonotonePolynomial q) (hr : MonotonePolynomial r)
    {a b : Fin 2 →₀ ℕ} (ha : a ∈ q.support) (hb : b ∈ r.support) :
    a + b ∈ (q * r).support := by
  classical
  rw [MvPolynomial.mem_support_iff] at ha hb ⊢
  rw [MvPolynomial.coeff_mul]
  apply ne_of_gt
  have hpos : 0 < q.coeff a * r.coeff b :=
    mul_pos (lt_of_le_of_ne (hq a) (Ne.symm ha)) (lt_of_le_of_ne (hr b) (Ne.symm hb))
  calc 0 < q.coeff a * r.coeff b := hpos
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b), q.coeff x.1 * r.coeff x.2 := by
      have hmem : ((a, b) : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) ∈
          Finset.HasAntidiagonal.antidiagonal (a + b) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      exact Finset.single_le_sum (f := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) =>
        q.coeff x.1 * r.coeff x.2) (fun x _ => mul_nonneg (hq _) (hr _)) hmem

lemma exists_of_mem_support_mul {q r : MvPolynomial (Fin 2) ℝ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (q * r).support) :
    ∃ a ∈ q.support, ∃ b ∈ r.support, a + b = m := by
  classical
  have := MvPolynomial.support_mul q r hm
  exact Finset.mem_add.mp this

lemma key {q r : MvPolynomial (Fin 2) ℝ} (hq : MonotonePolynomial q)
    (hr : MonotonePolynomial r) (h : (q * r).support = S0) :
    q.support = S0 ∨ r.support = S0 := by
  have hs0 : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ∈ (q * r).support := by rw [h]; exact s0_mem
  have hs1 : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ∈ (q * r).support := by rw [h]; exact s1_mem
  obtain ⟨a, ha, b, hb, hab⟩ := exists_of_mem_support_mul hs0
  obtain ⟨a', ha', b', hb', hab'⟩ := exists_of_mem_support_mul hs1
  have hmem : ∀ x ∈ q.support, ∀ y ∈ r.support,
      x + y = Finsupp.single 0 3 ∨ x + y = Finsupp.single 1 2 := by
    intro x hx y hy
    have := mem_support_mul_of_monotone hq hr hx hy
    rw [h] at this
    simpa [S0] using this
  have e0 := DFunLike.congr_fun hab 0
  have e1 := DFunLike.congr_fun hab 1
  have e0' := DFunLike.congr_fun hab' 0
  have e1' := DFunLike.congr_fun hab' 1
  simp at e0 e1 e0' e1'
  rcases hmem a ha b' hb' with h1 | h1
  · have f0 := DFunLike.congr_fun h1 0
    have f1 := DFunLike.congr_fun h1 1
    simp at f0 f1
    left
    have hb0 : b = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    have ha_eq : a = Finsupp.single 0 3 := by
      ext i; fin_cases i <;> simp <;> omega
    have ha'_eq : a' = Finsupp.single 1 2 := by
      ext i; fin_cases i <;> simp <;> omega
    apply Finset.Subset.antisymm
    · intro x hx
      have := mem_support_mul_of_monotone hq hr hx (hb0 ▸ hb)
      rw [add_zero, h] at this
      exact this
    · intro x hx
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [← ha_eq]; exact ha
      · rw [← ha'_eq]; exact ha'
  · have f0 := DFunLike.congr_fun h1 0
    have f1 := DFunLike.congr_fun h1 1
    simp at f0 f1
    right
    have ha0 : a = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    have hb_eq : b = Finsupp.single 0 3 := by
      ext i; fin_cases i <;> simp <;> omega
    have hb'_eq : b' = Finsupp.single 1 2 := by
      ext i; fin_cases i <;> simp <;> omega
    apply Finset.Subset.antisymm
    · intro x hx
      have := mem_support_mul_of_monotone hq hr (ha0 ▸ ha) hx
      rw [zero_add, h] at this
      exact this
    · intro x hx
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [← hb_eq]; exact hb
      · rw [← hb'_eq]; exact hb'

lemma wt_le_one_of_not_mem {q : MvPolynomial (Fin 2) ℝ}
    (hq : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ∉ q.support) : wt q ≤ 1 := by
  apply wt_le_one
  intro h
  rw [h] at hq
  exact hq s0_mem

/-- The weight as a `PolynomialWeight`. -/
def W : PolynomialWeight (Fin 2) where
  weight := wt
  add_le := by
    intro q r _ _
    by_cases hq0 : q = 0
    · subst hq0; simp [wt_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [wt_zero]
    have h1 := one_le_wt hq0
    have h2 := one_le_wt hr0
    have h3 := wt_le_two (q + r)
    calc wt (q + r) ≤ 2 := h3
      _ = 1 + 1 := by norm_num
      _ ≤ wt q + wt r := add_le_add h1 h2
  mul_le := by
    intro q r hq hr
    by_cases hq0 : q = 0
    · subst hq0; simp [wt_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [wt_zero]
    have h1 := one_le_wt hq0
    have h2 := one_le_wt hr0
    by_cases hs : (q * r).support = S0
    · rcases key hq hr hs with hqs | hrs
      · rw [wt_eq_two hqs]
        calc wt (q * r) ≤ 2 := wt_le_two _
          _ = 2 * 1 := by norm_num
          _ ≤ 2 * wt r := by gcongr
      · rw [wt_eq_two hrs]
        calc wt (q * r) ≤ 2 := wt_le_two _
          _ = 1 * 2 := by norm_num
          _ ≤ wt q * 2 := by gcongr
    · calc wt (q * r) ≤ 1 := wt_le_one hs
        _ = 1 * 1 := by norm_num
        _ ≤ wt q * wt r := by gcongr
  variable_le := by
    intro x
    apply wt_le_one_of_not_mem
    classical
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X]
    simp [Finsupp.single_eq_single_iff]
  constant_le := by
    intro c
    apply wt_le_one_of_not_mem
    classical
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C]
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
      intro h
      have := DFunLike.congr_fun h 0
      simp at this
    simp [hne]

/-- Growth function: `1, 1, 2, 2, 2, ...`. -/
def Gr (n : ℕ) : NNReal := if n ≤ 1 then 1 else 2

/-- A lower-bound function satisfying (7.3) and (7.4) with `L 3 1 = 6`. -/
def Lf (n d : ℕ) : ℝ≥0∞ :=
  if n = 1 then 1 else if d = 0 then ⊤ else if n = 3 ∧ d = 1 then 6 else 0

/-- The formula `x*x*x + y*y` with five leaves and product depth one. -/
def Fm : Formula (Fin 2) :=
  .add 1 ![.mul 2 ![.variable 1 0, .variable 1 0, .variable 1 0],
    .mul 1 ![.variable 1 1, .variable 1 1]]

/-- The polynomial `x^3 + y^2`. -/
def P : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + X 1 ^ 2

lemma Fm_eval : Fm.eval = P := by
  simp [Fm, P, Formula.eval, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

lemma Fm_leaves : Fm.leaves = 5 := by
  decide

lemma Fm_mulDepth : Fm.mulDepth = 1 := by
  decide

lemma P_coeff (m : Fin 2 →₀ ℕ) :
    P.coeff m = (if Finsupp.single 0 3 = m then 1 else 0) +
      (if Finsupp.single 1 2 = m then 1 else 0) := by
  classical
  simp [P, MvPolynomial.coeff_add, MvPolynomial.coeff_X_pow]

lemma P_support : P.support = S0 := by
  ext m
  rw [MvPolynomial.mem_support_iff, P_coeff]
  simp only [S0, Finset.mem_insert, Finset.mem_singleton]
  by_cases h0 : Finsupp.single 0 3 = m
  · subst h0
    have : (Finsupp.single 1 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
      simp [Finsupp.single_eq_single_iff]
    simp [this]
  · by_cases h1 : Finsupp.single 1 2 = m
    · subst h1
      simp [h0]
    · simp [h0, h1, Ne.symm h0, Ne.symm h1]

lemma P_monotone : MonotonePolynomial P := by
  intro m
  rw [P_coeff]
  split_ifs <;> norm_num

lemma P_totalDegree : P.totalDegree = 3 := by
  unfold MvPolynomial.totalDegree
  rw [P_support]
  simp [S0]

lemma W_weight_P : W.weight P = 2 := wt_eq_two P_support

lemma Gr_mono : Monotone Gr := by
  intro a b hab
  unfold Gr
  split_ifs with h1 h2 h2
  · exact le_rfl
  · norm_num
  · omega
  · exact le_rfl

lemma one_le_Gr (n : ℕ) : 1 ≤ Gr n := by
  unfold Gr; split_ifs <;> norm_num

lemma compatible : Compatible P W Gr := by
  refine ⟨Gr_mono, one_le_Gr, ?_, ?_⟩
  · intro q _
    by_cases hq : q.support = S0
    · have h3 : 3 ≤ q.totalDegree := by
        have := MvPolynomial.le_totalDegree (p := q) (s := Finsupp.single 0 3)
          (by rw [hq]; exact s0_mem)
        simpa using this
      have hG : Gr q.totalDegree = 2 := by
        unfold Gr; rw [if_neg (by omega)]
      show wt q ≤ Gr q.totalDegree
      rw [hG]; exact wt_le_two q
    · show wt q ≤ Gr q.totalDegree
      exact (wt_le_one hq).trans (one_le_Gr _)
  · intro m hm
    rw [P_support] at hm
    rw [W_weight_P]
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [Gr]

lemma lowerBound : LowerBoundConditions Gr Lf := by
  refine ⟨?_, ?_⟩
  · intro d; simp [Lf, Gr]
  · intro d ℓ hd hℓ ns hns
    by_cases hN : ∑ i, ns i = 1
    · -- all parts equal one
      have hall : ∀ i, ns i = 1 := by
        intro i
        have := Finset.single_le_sum (f := ns) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        have := hns i
        omega
      have hprod : ∏ i, Gr (ns i) = 1 := by
        simp [hall, Gr]
      have hsum : ∑ i, Lf (ns i) (d - 1) = (ℓ : ℝ≥0∞) := by
        simp [hall, Lf]
      rw [hN, hprod, hsum]
      simp only [Lf, Gr, if_true, le_refl, div_one, ENNReal.coe_one, one_mul]
      exact_mod_cast hℓ
    · have hd0 : d ≠ 0 := by omega
      by_cases h31 : ∑ i, ns i = 3 ∧ d = 1
      · obtain ⟨h3, rfl⟩ := h31
        by_cases hall : ∀ i, ns i = 1
        · have hℓ3 : ℓ = 3 := by
            have : ∑ i, ns i = ℓ := by simp [hall]
            omega
          subst hℓ3
          have hprod : ∏ i, Gr (ns i) = 1 := by
            simp [hall, Gr]
          have hsum : ∑ i, Lf (ns i) (1 - 1) = 3 := by
            simp [hall, Lf]
          rw [hprod, hsum, h3]
          simp only [Lf, Gr]
          norm_num
        · push Not at hall
          obtain ⟨i, hi⟩ := hall
          have htop : ∑ j, Lf (ns j) (1 - 1) = ⊤ := by
            apply ENNReal.sum_eq_top.mpr
            exact ⟨i, Finset.mem_univ _, by simp [Lf, hi]⟩
          have hne : (↑(Gr (∑ i, ns i) / ∏ i, Gr (ns i)) : ℝ≥0∞) ≠ 0 := by
            have h1 : Gr (∑ i, ns i) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_Gr _))
            have h2 : ∏ i, Gr (ns i) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (lt_of_lt_of_le zero_lt_one
                (one_le_Gr _)))
            exact_mod_cast div_ne_zero h1 h2
          rw [htop, ENNReal.mul_top hne]
          exact le_top
      · have : Lf (∑ i, ns i) d = 0 := by
          simp only [Lf, hN, hd0, h31, if_false]
        rw [this]
        exact zero_le

end

end P2M_99a53031

open P2M_99a53031 in
theorem solution : ¬ (∀ {σ : Type} (p : MvPolynomial σ ℝ)
    (hp : MonotonePolynomial p) (hn : 1 ≤ p.totalDegree)
    (w : PolynomialWeight σ) (Gr : ℕ → NNReal)
    (hc : Compatible p w Gr) (L : ℕ → ℕ → ℝ≥0∞)
    (hL : LowerBoundConditions Gr L) (F : Formula σ) (hF : F.eval = p),
    L p.totalDegree F.mulDepth ≤ (F.leaves : ℝ≥0∞)) := by
  intro h
  have := h (σ := Fin 2) P P_monotone (by rw [P_totalDegree]; norm_num) W Gr compatible Lf
    lowerBound Fm Fm_eval
  rw [P_totalDegree, Fm_mulDepth, Fm_leaves] at this
  simp [Lf] at this
  norm_num at this
