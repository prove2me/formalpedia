-- Prove2me | solution 1 for AdaptiveRLDC.LowerBound.claim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:37:33.26664+00:00
-- url     : https://prove2.me/submissions/f22a4ea9-8553-461d-9215-01e80b42508e

import Definitions.hex_c7.hex_ff.Def_AdaptiveRLDC_LowerBound_CappedEstimator
import Definitions.hex_8c.hex_bd.Def_AdaptiveRLDC_LowerBound_SetOperations
import Definitions.hex_d2.hex_ba.Def_AdaptiveRLDC_LowerBound_SelfBounding

open scoped BigOperators
noncomputable section

namespace AdaptiveRLDC.LowerBound.Claim46

open Classical

lemma monomial_nonneg {n : ℕ} (x : Cube n) (S : Sets n) : 0 ≤ monomial x S :=
  Finset.prod_nonneg (fun i _ => by split <;> norm_num)

lemma monomial_mono {n : ℕ} {x y : Cube n} (hxy : x ≤ y) (S : Sets n) :
    monomial x S ≤ monomial y S := by
  unfold monomial
  apply Finset.prod_le_prod
  · intro i _; split <;> norm_num
  · intro i _
    have h := hxy i
    cases hx : x i <;> cases hy : y i <;> simp_all <;> exact absurd h (not_le.mpr Bool.false_lt_true)

lemma htTerm_mono_x {n : ℕ} {μ : Sets n → ℝ} (hμ : ∀ S, 0 ≤ μ S) {p : ℝ} (hp : 0 < p)
    {x y : Cube n} (hxy : x ≤ y) (S : Sets n) : htTerm μ p x S ≤ htTerm μ p y S :=
  mul_le_mul_of_nonneg_left (monomial_mono hxy S) (div_nonneg (hμ S) (pow_nonneg hp.le _))

lemma htTerm_mono_ρ {n : ℕ} {μ μ' : Sets n → ℝ} (h : ∀ S, μ S ≤ μ' S) {p : ℝ} (hp : 0 < p)
    (x : Cube n) (S : Sets n) : htTerm μ p x S ≤ htTerm μ' p x S :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h S) (pow_nonneg hp.le _))
    (monomial_nonneg x S)

lemma cht_le_ht {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) : cht μ p Γ x ≤ ht μ p x := by
  apply csSup_le (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact Finset.sum_le_sum (fun S _ => (hw.1 S).2)

lemma cht_mono_x {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) {x y : Cube n} (hxy : x ≤ y) :
    cht μ p Γ x ≤ cht μ p Γ y := by
  apply csSup_le_csSup (chtValues_bddAbove μ p Γ y) (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, ⟨fun S => ⟨(hw.1 S).1, (hw.1 S).2.trans (htTerm_mono_x hμ.1 hp hxy S)⟩, hw.2⟩, rfl⟩

lemma cht_mono_ρ {n : ℕ} {μ μ' : Sets n → ℝ} (hμ : IsSubdistribution μ)
    (h : ∀ S, μ S ≤ μ' S) {p Γ : ℝ} (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) :
    cht μ p Γ x ≤ cht μ' p Γ x := by
  apply csSup_le_csSup (chtValues_bddAbove μ' p Γ x) (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
  rintro v ⟨w, hw, rfl⟩
  exact ⟨w, ⟨fun S => ⟨(hw.1 S).1, (hw.1 S).2.trans (htTerm_mono_ρ h hp x S)⟩, hw.2⟩, rfl⟩

lemma monomial_update_of_not_mem {n : ℕ} (x : Cube n) (i : Fin n) (b c : Bool)
    {S : Sets n} (hi : i ∉ S) :
    monomial (Function.update x i b) S = monomial (Function.update x i c) S := by
  unfold monomial
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update_of_ne hji]

lemma cht_deriv_le {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) (i : Fin n) :
    cht μ p Γ (Function.update x i true) ≤ cht μ p Γ (Function.update x i false) + Γ := by
  show sSup (chtValues μ p Γ _) ≤ _
  apply csSup_le (chtValues_nonempty μ hμ p Γ hp hΓ.le _)
  rintro v ⟨w, hw, rfl⟩
  set w' : Sets n → ℝ := fun S => if i ∈ S then 0 else w S with hw'
  have hfeas : CHTFeasible μ p Γ (Function.update x i false) w' := by
    refine ⟨fun S => ?_, fun j => ?_⟩
    · by_cases hiS : i ∈ S
      · simp only [hw', hiS, if_true]
        exact ⟨le_rfl, mul_nonneg (div_nonneg (hμ.1 S) (pow_nonneg hp.le _))
          (monomial_nonneg _ S)⟩
      · simp only [hw', hiS, if_false]
        refine ⟨(hw.1 S).1, (hw.1 S).2.trans (le_of_eq ?_)⟩
        unfold htTerm
        rw [monomial_update_of_not_mem x i true false hiS]
    · refine le_trans (Finset.sum_le_sum fun S _ => ?_) (hw.2 j)
      by_cases hjS : j ∈ S
      · simp only [hjS, if_true, hw']
        split
        · exact (hw.1 S).1
        · exact le_rfl
      · simp [hjS]
  have hle : ∑ S, w' S ≤ cht μ p Γ (Function.update x i false) :=
    le_csSup (chtValues_bddAbove μ p Γ _) ⟨w', hfeas, rfl⟩
  have hsplit : ∑ S, w S = ∑ S, w' S + ∑ S : Sets n, (if i ∈ S then w S else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hiS : i ∈ S <;> simp [hw', hiS]
  rw [hsplit]
  linarith [hw.2 i]


lemma cht_nonneg {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) : 0 ≤ cht μ p Γ x := by
  refine le_csSup (chtValues_bddAbove μ p Γ x) ⟨fun _ => 0, ⟨fun S => ⟨le_rfl, ?_⟩, ?_⟩, by simp⟩
  · exact mul_nonneg (div_nonneg (hμ.1 S) (pow_nonneg hp.le _)) (monomial_nonneg x S)
  · intro i; simpa using hΓ.le

/-- The cube with coordinate `i` set to false and the others read from `z`. -/
def fill {n : ℕ} (i : Fin n) (z : {j : Fin n // j ≠ i} → Bool) : Cube n :=
  fun j => if h : j = i then false else z ⟨j, h⟩

lemma fill_eq {n : ℕ} (x : Cube n) (i : Fin n) :
    fill i (fun j => x j.val) = Function.update x i false := by
  funext j
  by_cases h : j = i
  · subst h; simp [fill]
  · simp [fill, h]

lemma diff_le_one {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) (i : Fin n) :
    cht μ p Γ x ≤ cht μ p Γ (Function.update x i false) + Γ := by
  refine le_trans (cht_mono_x hμ hp hΓ ?_) (cht_deriv_le hμ hp hΓ x i)
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

lemma diff_nonneg {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (hΓ : 0 < Γ) (x : Cube n) (i : Fin n) :
    cht μ p Γ (Function.update x i false) ≤ cht μ p Γ x := by
  refine cht_mono_x hμ hp hΓ ?_
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Deleting coordinate `i` keeps the part of a feasible `w` on sets avoiding `i`. -/
lemma del_ge {n : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ) {p Γ : ℝ}
    (hp : 0 < p) (x : Cube n) (i : Fin n) (w : Sets n → ℝ)
    (hw : CHTFeasible μ p Γ x w) :
    ∑ S, w S - ∑ S : Sets n, (if i ∈ S then w S else 0) ≤
      cht μ p Γ (Function.update x i false) := by
  set w' : Sets n → ℝ := fun S => if i ∈ S then 0 else w S with hw'
  have hfeas : CHTFeasible μ p Γ (Function.update x i false) w' := by
    refine ⟨fun S => ?_, fun j => ?_⟩
    · by_cases hiS : i ∈ S
      · simp only [hw', hiS, if_true]
        exact ⟨le_rfl, mul_nonneg (div_nonneg (hμ.1 S) (pow_nonneg hp.le _))
          (monomial_nonneg _ S)⟩
      · simp only [hw', hiS, if_false]
        refine ⟨(hw.1 S).1, (hw.1 S).2.trans (le_of_eq ?_)⟩
        unfold htTerm
        congr 1
        unfold monomial
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp [Function.update_of_ne hji]
    · refine le_trans (Finset.sum_le_sum fun S _ => ?_) (hw.2 j)
      by_cases hjS : j ∈ S
      · simp only [hjS, if_true, hw']
        split
        · exact (hw.1 S).1
        · exact le_rfl
      · simp [hjS]
  have hle : ∑ S, w' S ≤ cht μ p Γ (Function.update x i false) :=
    le_csSup (chtValues_bddAbove μ p Γ _) ⟨w', hfeas, rfl⟩
  have hsplit : ∑ S, w S = ∑ S, w' S + ∑ S : Sets n, (if i ∈ S then w S else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hiS : i ∈ S <;> simp [hw', hiS]
  linarith

lemma card_sum_le {n q : ℕ} {μ : Sets n → ℝ} (hμ : IsSubdistribution μ)
    (hs : SupportedAtMost μ q) {p Γ : ℝ} (x : Cube n) (w : Sets n → ℝ)
    (hw : CHTFeasible μ p Γ x w) :
    ∑ i : Fin n, ∑ S : Sets n, (if i ∈ S then w S else 0) ≤ (q : ℝ) * ∑ S, w S := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rcases (hμ.1 S).lt_or_eq with h | h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs S h) (hw.1 S).1
  · have : w S = 0 := by
      apply le_antisymm _ (hw.1 S).1
      refine (hw.1 S).2.trans (le_of_eq ?_)
      simp [htTerm, ← h]
    simp [this]

end AdaptiveRLDC.LowerBound.Claim46

open AdaptiveRLDC.LowerBound AdaptiveRLDC.LowerBound.Claim46 in
theorem solution {n q : ℕ} (μ : Sets n → ℝ) (hμ : IsSubdistribution μ)
    (hs : SupportedAtMost μ q) (p Γ : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hΓ : 0 < Γ) :
    StronglySelfBounding (fun x => cht μ p Γ x / Γ) (q : ℝ) 0 := by
  refine ⟨Nat.cast_nonneg q, le_rfl, fun x => div_nonneg (cht_nonneg hμ hp hΓ x) hΓ.le,
    fun i z => cht μ p Γ (fill i z) / Γ, fun i z => div_nonneg (cht_nonneg hμ hp hΓ _) hΓ.le,
    fun i x => ?_, fun x => ?_⟩
  · simp only [fill_eq]
    rw [← sub_div]
    refine ⟨div_nonneg (sub_nonneg.mpr (diff_nonneg hμ hp hΓ x i)) hΓ.le, ?_⟩
    rw [div_le_one hΓ]
    linarith [diff_le_one hμ hp hΓ x i]
  · simp only [fill_eq, ← sub_div, ← Finset.sum_div, add_zero, mul_div_assoc']
    rw [div_le_div_iff_of_pos_right hΓ]
    set c := cht μ p Γ x
    -- for every feasible w the deficit is controlled by `c - Σ w`
    have key : ∀ w, CHTFeasible μ p Γ x w →
        ∑ i : Fin n, (c - cht μ p Γ (Function.update x i false)) ≤
          (q : ℝ) * c + (n : ℝ) * (c - ∑ S, w S) := by
      intro w hw
      have h1 : ∀ i : Fin n, c - cht μ p Γ (Function.update x i false) ≤
          (c - ∑ S, w S) + ∑ S : Sets n, (if i ∈ S then w S else 0) := fun i => by
        linarith [del_ge hμ hp x i w hw]
      have h2 := card_sum_le hμ hs x w hw
      have h3 : ∑ S, w S ≤ c := le_csSup (chtValues_bddAbove μ p Γ x) ⟨w, hw, rfl⟩
      calc _ ≤ ∑ i : Fin n, ((c - ∑ S, w S) + ∑ S : Sets n, (if i ∈ S then w S else 0)) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = (n : ℝ) * (c - ∑ S, w S) + ∑ i : Fin n, ∑ S : Sets n, (if i ∈ S then w S else 0) := by
            rw [Finset.sum_add_distrib]; simp; ring
        _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hδ : 0 < ε / (n + 1) := div_pos hε (by positivity)
    obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (chtValues_nonempty μ hμ p Γ hp hΓ.le x)
        (show c - ε / (n + 1) < c by linarith)
    have hk := key w hw
    have hn : (n : ℝ) * (c - ∑ S, w S) < ε := by
      have : (n : ℝ) * (c - ∑ S, w S) ≤ (n : ℝ) * (ε / (n + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
      have h' : (n : ℝ) * (ε / (n + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
