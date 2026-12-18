-- Prove2me | solution 1 for BoundedRandDistortion.fact_2_1_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:42.952907+00:00
-- url     : https://prove2.me/submissions/4d6ef145-ded3-49a9-bfac-a5d4bc743749

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped Classical BigOperators

namespace BoundedRandDistortion

section basics

variable {V C : Type*} [Fintype V] [Fintype C]

lemma pref_irrefl (E : Election V C) (v : V) (a : C) : ¬ E.prefers v a a := by
  haveI := E.strictTotal v
  exact irrefl_of (E.prefers v) a

lemma pref_trans (E : Election V C) (v : V) {a b c : C} (h1 : E.prefers v a b)
    (h2 : E.prefers v b c) : E.prefers v a c := by
  haveI := E.strictTotal v
  exact trans_of (E.prefers v) h1 h2

lemma pref_asymm (E : Election V C) (v : V) {a b : C} (h : E.prefers v a b) :
    ¬ E.prefers v b a := fun h' => pref_irrefl E v a (pref_trans E v h h')

lemma pref_total (E : Election V C) (v : V) {a b : C} (h : a ≠ b) :
    E.prefers v a b ∨ E.prefers v b a := by
  haveI := E.strictTotal v
  rcases trichotomous_of (E.prefers v) a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 h
  · exact Or.inr h1

lemma pref_not_iff (E : Election V C) (v : V) {a b : C} (h : a ≠ b) :
    ¬ E.prefers v a b ↔ E.prefers v b a := by
  constructor
  · intro h1; rcases pref_total E v h with h2 | h2
    · exact absurd h2 h1
    · exact h2
  · intro h1; exact pref_asymm E v h1

lemma card_pos_real [Nonempty V] : (0 : ℝ) < Fintype.card V := by
  exact_mod_cast Fintype.card_pos

lemma voterFrac_eq_sum (P : V → Prop) :
    voterFrac V P = (∑ v, if P v then (1 : ℝ) else 0) / (Fintype.card V : ℝ) := by
  unfold voterFrac
  congr 1
  rw [Finset.card_filter]
  push_cast
  rfl

lemma voterFrac_nonneg (P : V → Prop) : 0 ≤ voterFrac V P := by
  unfold voterFrac; positivity

lemma voterFrac_le_one [Nonempty V] (P : V → Prop) : voterFrac V P ≤ 1 := by
  unfold voterFrac
  rw [div_le_one card_pos_real]
  have : (Finset.univ.filter P).card ≤ Fintype.card V := by
    simpa using Finset.card_filter_le (Finset.univ : Finset V) P
  exact_mod_cast this

lemma voterFrac_mono {P Q : V → Prop} (h : ∀ v, P v → Q v) : voterFrac V P ≤ voterFrac V Q := by
  rw [voterFrac_eq_sum, voterFrac_eq_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro v _
  by_cases hp : P v
  · simp [hp, h v hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

lemma voterFrac_or_le (P Q : V → Prop) :
    voterFrac V (fun v => P v ∨ Q v) ≤ voterFrac V P + voterFrac V Q := by
  rw [voterFrac_eq_sum, voterFrac_eq_sum, voterFrac_eq_sum, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq]

lemma voterFrac_add_not [Nonempty V] (P : V → Prop) :
    voterFrac V P + voterFrac V (fun v => ¬ P v) = 1 := by
  rw [voterFrac_eq_sum, voterFrac_eq_sum, ← add_div, div_eq_one_iff_eq card_pos_real.ne',
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
  · simp
  · intro v _; by_cases h : P v <;> simp [h]

lemma sPair_nonneg (E : Election V C) (i j : C) : 0 ≤ sPair E i j := by
  unfold sPair; split_ifs
  · norm_num
  · exact voterFrac_nonneg _

lemma sPair_le_one [Nonempty V] (E : Election V C) (i j : C) : sPair E i j ≤ 1 := by
  unfold sPair; split_ifs
  · norm_num
  · exact voterFrac_le_one _

lemma sPair_of_ne (E : Election V C) {i j : C} (h : i ≠ j) :
    sPair E i j = voterFrac V (fun v => E.prefers v i j) := by
  unfold sPair; simp [h]

lemma sPair_swap [Nonempty V] (E : Election V C) (i j : C) : sPair E i j + sPair E j i = 1 := by
  by_cases h : i = j
  · subst h; unfold sPair; norm_num
  · rw [sPair_of_ne E h, sPair_of_ne E (Ne.symm h)]
    have : (fun v => E.prefers v j i) = (fun v => ¬ E.prefers v i j) := by
      funext v; exact propext (pref_not_iff E v h).symm
    rw [this]; exact voterFrac_add_not _

lemma sPair_self (E : Election V C) (i : C) : sPair E i i = 1 / 2 := by
  unfold sPair; simp

/-- Lemma 2.2 for candidates: `s_{x≻y} ≤ s_{x≻z} + s_{z≻y}`. -/
lemma sPair_triangle [Nonempty V] (E : Election V C) (x y z : C) :
    sPair E x y ≤ sPair E x z + sPair E z y := by
  by_cases hxy : x = y
  · subst hxy; rw [sPair_self, sPair_swap]; norm_num
  by_cases hzx : z = x
  · subst hzx; rw [sPair_self]; linarith [sPair_nonneg E z y]
  by_cases hzy : z = y
  · subst hzy; rw [sPair_self]; linarith [sPair_nonneg E x z]
  rw [sPair_of_ne E hxy, sPair_of_ne E (Ne.symm hzx), sPair_of_ne E hzy]
  calc voterFrac V (fun v => E.prefers v x y)
      ≤ voterFrac V (fun v => E.prefers v x z ∨ E.prefers v z y) := by
        apply voterFrac_mono
        intro v hv
        rcases pref_total E v (Ne.symm hzx) with h | h
        · exact Or.inl h
        · exact Or.inr (pref_trans E v h hv)
    _ ≤ _ := voterFrac_or_le _ _

end basics

section ML

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The point-mass lottery. -/
noncomputable def pointLottery (a : C) : C → ℝ := fun c => if c = a then 1 else 0

lemma pointLottery_isLottery (a : C) : IsLottery (pointLottery a) := by
  refine ⟨fun c => ?_, ?_⟩
  · unfold pointLottery; split_ifs <;> norm_num
  · unfold pointLottery; simp

lemma sLot_self [Nonempty V] (E : Election V C) (D : C → ℝ) (hD : IsLottery D) :
    sLot E D D = 1 / 2 := by
  unfold sLot
  have h1 : ∑ i, ∑ j, D i * D j * sPair E i j = ∑ i, ∑ j, D i * D j * sPair E j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ i, ∑ j, D i * D j * sPair E i j + ∑ i, ∑ j, D i * D j * sPair E j i = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, sPair_swap, mul_one]
    rw [← Finset.sum_mul_sum, hD.2]; norm_num
  linarith

lemma sLot_point_left (E : Election V C) (a : C) (D : C → ℝ) :
    sLot E (pointLottery a) D = sCandLot E a D := by
  unfold sLot sCandLot pointLottery
  simp [Finset.sum_ite_eq']

/-- A Maximal Lottery is a lottery with `s_{a≻D} ≤ 1/2` for every candidate `a`. -/
lemma isMaximalLottery_iff [Nonempty V] (E : Election V C) (D : C → ℝ) :
    IsMaximalLottery E D ↔ IsLottery D ∧ ∀ a, sCandLot E a D ≤ 1 / 2 := by
  constructor
  · rintro ⟨h, hA, _⟩
    refine ⟨h, fun a => ?_⟩
    have := hA ⟨pointLottery a, pointLottery_isLottery a⟩
    simp only [condorcetPayoffA] at this
    rwa [sLot_point_left, sLot_self E D h] at this
  · rintro ⟨h, ha⟩
    refine ⟨h, ?_, ?_⟩
    · intro a'
      simp only [condorcetPayoffA]
      rw [sLot_self E D h]
      unfold sLot
      calc ∑ i, ∑ j, a'.1 i * D j * sPair E i j = ∑ i, a'.1 i * sCandLot E i D := by
            apply Finset.sum_congr rfl; intro i _; unfold sCandLot
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ i, a'.1 i * (1 / 2) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (ha i) (a'.2.1 i)
        _ = 1 / 2 := by rw [← Finset.sum_mul, a'.2.2]; norm_num
    · intro b'
      simp only [condorcetPayoffB]
      rw [sLot_self E D h]
      unfold sLot
      calc ∑ i, ∑ j, b'.1 i * D j * sPair E i j = ∑ i, b'.1 i * sCandLot E i D := by
            apply Finset.sum_congr rfl; intro i _; unfold sCandLot
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ i, b'.1 i * (1 / 2) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (ha i) (b'.2.1 i)
        _ = 1 / 2 := by rw [← Finset.sum_mul, b'.2.2]; norm_num

lemma sLotCand_eq [Nonempty V] (E : Election V C) (D : C → ℝ) (hD : IsLottery D) (j : C) :
    sLotCand E D j = 1 - sCandLot E j D := by
  unfold sLotCand sCandLot
  have : ∀ i, D i * sPair E i j = D i - D i * sPair E j i := by
    intro i; rw [show sPair E i j = 1 - sPair E j i by linarith [sPair_swap E i j]]; ring
  simp_rw [this, Finset.sum_sub_distrib, hD.2]

/-- Fact 4.3. -/
lemma support_tie [Nonempty V] (E : Election V C) (D : C → ℝ) (hD : IsMaximalLottery E D)
    (j : C) (hj : 0 < D j) : sCandLot E j D = 1 / 2 := by
  rw [isMaximalLottery_iff] at hD
  obtain ⟨hL, ha⟩ := hD
  have hsum : ∑ i, D i * (1 / 2 - sCandLot E i D) = 0 := by
    have h1 : ∑ i, D i * sCandLot E i D = sLot E D D := by
      unfold sLot sCandLot
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sLot_self E D hL, ← Finset.sum_mul, hL.2]
    norm_num
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ D i * (1 / 2 - sCandLot E i D) := by
    intro i _; exact mul_nonneg (hL.1 i) (by linarith [ha i])
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ j)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- `M(A,A) = P(A)^2/2`. -/
lemma blockSum_self [Nonempty V] (E : Election V C) (D : C → ℝ) (A : Finset C) :
    ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E a b = (∑ a ∈ A, D a) ^ 2 / 2 := by
  have h1 : ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E a b =
      ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E b a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E a b +
      ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E b a = (∑ a ∈ A, D a) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, sPair_swap, mul_one]
    rw [← Finset.sum_mul_sum, sq]
  linarith

/-- Fact 4.2 (one inequality, unnormalised): `M(A,B) ≤ P(A) P(B)/2` for an ML and a
partition `A ⊔ B` of the candidates. -/
lemma blockSum_le [Nonempty V] (E : Election V C) (D : C → ℝ) (hL : IsLottery D)
    (ha : ∀ a, sCandLot E a D ≤ 1 / 2) (A B : Finset C) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) :
    ∑ a ∈ A, ∑ b ∈ B, D a * D b * sPair E a b ≤ (∑ a ∈ A, D a) * (∑ a ∈ B, D a) / 2 := by
  have hPAB : ∑ a ∈ A, D a + ∑ a ∈ B, D a = 1 := by
    rw [← Finset.sum_union hdisj, hcov]; exact hL.2
  have h1 : ∑ a ∈ A, D a * sCandLot E a D ≤ ∑ a ∈ A, D a * (1 / 2) := by
    apply Finset.sum_le_sum; intro a _; exact mul_le_mul_of_nonneg_left (ha a) (hL.1 a)
  have h2 : ∑ a ∈ A, D a * sCandLot E a D =
      ∑ a ∈ A, ∑ b ∈ A, D a * D b * sPair E a b + ∑ a ∈ A, ∑ b ∈ B, D a * D b * sPair E a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    unfold sCandLot
    rw [Finset.mul_sum, ← hcov, Finset.sum_union hdisj]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring
  rw [h2, blockSum_self, ← Finset.sum_mul] at h1
  have : ∑ a ∈ B, D a = 1 - ∑ a ∈ A, D a := by linarith
  rw [this]; nlinarith

lemma exists_pos_of_sum_pos {s : Finset C} {D : C → ℝ} (h : 0 < ∑ c ∈ s, D c) :
    ∃ c ∈ s, 0 < D c := by
  by_contra hc
  push Not at hc
  have : ∑ c ∈ s, D c ≤ 0 := Finset.sum_nonpos hc
  linarith

/-- Lemma 4.4. -/
theorem two_step_path [Nonempty V] (E : Election V C) (D : C → ℝ) (hD : IsMaximalLottery E D)
    (jstar : C) (hj : 0 < D jstar) (istar : C) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    ∃ k : C, θ ≤ sPair E jstar k ∧ 1 / 2 - θ ≤ sPair E k istar := by
  have htie := support_tie E D hD jstar hj
  rw [isMaximalLottery_iff] at hD
  obtain ⟨hL, ha⟩ := hD
  by_contra hcon
  push Not at hcon
  -- Y-part
  set p : C → Prop := fun k => θ ≤ sPair E jstar k
  set Y := Finset.univ.filter p
  set A := Finset.univ.filter (fun c => ¬ p c)
  set PY := ∑ c ∈ Y, D c
  set PA := ∑ c ∈ A, D c
  have hPYA : PY + PA = 1 := by
    simp only [PY, PA, Y, A]; rw [Finset.sum_filter_add_sum_filter_not]; exact hL.2
  set U := ∑ a ∈ A, D a * sPair E jstar a
  set W := ∑ k ∈ Y, D k * sPair E jstar k
  have hUW : U + W = 1 / 2 := by
    rw [← htie]; unfold sCandLot
    simp only [U, W, A, Y]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hMAY : ∑ a ∈ A, ∑ b ∈ Y, D a * D b * sPair E a b ≤ PA * PY / 2 :=
    blockSum_le E D hL ha A Y (Finset.disjoint_filter_filter_not _ _ _).symm
      (by rw [Finset.union_comm]; exact Finset.filter_union_filter_not_eq p Finset.univ)
  have htri : PA * W ≤ PY * U + ∑ a ∈ A, ∑ b ∈ Y, D a * D b * sPair E a b := by
    have : PA * W = ∑ a ∈ A, ∑ b ∈ Y, D a * D b * sPair E jstar b := by
      simp only [PA, W]; rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [this]
    have h2 : PY * U = ∑ a ∈ A, ∑ b ∈ Y, D a * D b * sPair E jstar a := by
      simp only [PY, U]; rw [Finset.sum_mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _
    have hab := mul_nonneg (hL.1 a) (hL.1 b)
    have := sPair_triangle E jstar b a
    nlinarith
  have hU : U ≤ θ * PA := by
    simp only [U, PA]; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a ha'
    simp only [A, Finset.mem_filter, p, not_le] at ha'
    nlinarith [hL.1 a]
  have hUstrict : 0 < PA → U < θ * PA := by
    intro hpos
    obtain ⟨c, hc, hcpos⟩ := exists_pos_of_sum_pos hpos
    simp only [U, PA]; rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro a ha'
      simp only [A, Finset.mem_filter, p, not_le] at ha'
      nlinarith [hL.1 a]
    · refine ⟨c, hc, ?_⟩
      simp only [A, Finset.mem_filter, p, not_le] at hc
      nlinarith
  have hYineq : PA * (1 / 2 - PY / 2) ≤ U := by
    have e1 : PA * U + PA * W = PA / 2 := by rw [← mul_add, hUW]; ring
    have e2 : PA * U + PY * U = U := by rw [← add_mul, add_comm PA, hPYA, one_mul]
    linarith
  -- X-part
  set q : C → Prop := fun k => 1 / 2 - θ ≤ sPair E k istar
  set X := Finset.univ.filter q
  set A' := Finset.univ.filter (fun c => ¬ q c)
  set PX := ∑ c ∈ X, D c
  set PA' := ∑ c ∈ A', D c
  have hPXA : PX + PA' = 1 := by
    simp only [PX, PA', X, A']; rw [Finset.sum_filter_add_sum_filter_not]; exact hL.2
  set U' := ∑ a ∈ A', D a * sPair E a istar
  set W' := ∑ k ∈ X, D k * sPair E k istar
  have hUW' : 1 / 2 ≤ U' + W' := by
    have h1 : U' + W' = sLotCand E D istar := by
      unfold sLotCand
      simp only [U', W', A', X]
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    rw [h1, sLotCand_eq E D hL]; linarith [ha istar]
  have hMXA : ∑ a ∈ X, ∑ b ∈ A', D a * D b * sPair E a b ≤ PX * PA' / 2 :=
    blockSum_le E D hL ha X A' (Finset.disjoint_filter_filter_not _ _ _)
      (Finset.filter_union_filter_not_eq q Finset.univ)
  have htri' : PA' * W' ≤ PX * U' + ∑ a ∈ X, ∑ b ∈ A', D a * D b * sPair E a b := by
    have : PA' * W' = ∑ a ∈ X, ∑ b ∈ A', D a * D b * sPair E a istar := by
      simp only [PA', W']; rw [Finset.sum_mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [this]
    have h2 : PX * U' = ∑ a ∈ X, ∑ b ∈ A', D a * D b * sPair E b istar := by
      simp only [PX, U']; rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    rw [h2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _
    have hab := mul_nonneg (hL.1 a) (hL.1 b)
    have := sPair_triangle E a istar b
    nlinarith
  have hU' : U' ≤ (1 / 2 - θ) * PA' := by
    simp only [U', PA']; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a ha'
    simp only [A', Finset.mem_filter, q, not_le] at ha'
    nlinarith [hL.1 a]
  have hU'strict : 0 < PA' → U' < (1 / 2 - θ) * PA' := by
    intro hpos
    obtain ⟨c, hc, hcpos⟩ := exists_pos_of_sum_pos hpos
    simp only [U', PA']; rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro a ha'
      simp only [A', Finset.mem_filter, q, not_le] at ha'
      nlinarith [hL.1 a]
    · refine ⟨c, hc, ?_⟩
      simp only [A', Finset.mem_filter, q, not_le] at hc
      nlinarith
  have hXineq : PA' * (1 / 2 - PX / 2) ≤ U' := by
    have e1 : PA' / 2 ≤ PA' * U' + PA' * W' := by
      rw [← mul_add]; have : 0 ≤ PA' := Finset.sum_nonneg (fun c _ => hL.1 c); nlinarith
    have e2 : PA' * U' + PX * U' = U' := by rw [← add_mul, add_comm PA', hPXA, one_mul]
    linarith
  -- disjointness
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro c hcX hcY
    simp only [X, Y, Finset.mem_filter, q, p] at hcX hcY
    exact absurd hcX.2 (not_le.2 (hcon c hcY.2))
  have hXY : PX + PY ≤ 1 := by
    simp only [PX, PY]
    rw [← Finset.sum_union hdisj, ← hL.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => hL.1 c)
  have hPX0 : 0 ≤ PX := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hPY0 : 0 ≤ PY := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hPA0 : 0 ≤ PA := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hPA'0 : 0 ≤ PA' := Finset.sum_nonneg (fun c _ => hL.1 c)
  have key1 : 0 < PA → 1 / 2 - PY / 2 < θ := fun h => by
    have := lt_of_le_of_lt hYineq (hUstrict h)
    rw [mul_comm θ] at this; exact lt_of_mul_lt_mul_left this h.le
  have key2 : 0 < PA' → 1 / 2 - PX / 2 < 1 / 2 - θ := fun h => by
    have := lt_of_le_of_lt hXineq (hU'strict h)
    rw [mul_comm (1 / 2 - θ)] at this; exact lt_of_mul_lt_mul_left this h.le
  rcases hPA0.eq_or_lt with h0 | h0
  · have hPY1 : PY = 1 := by linarith
    have hPX : PX = 0 := by linarith
    have := key2 (by linarith)
    linarith
  · have k1 := key1 h0
    rcases hPA'0.eq_or_lt with h0' | h0'
    · have hPX1 : PX = 1 := by linarith
      linarith
    · have k2 := key2 h0'
      linarith

end ML

section metric

variable {V C : Type*} [Fintype V] [Fintype C]

lemma two_step_voter (dj dk di xj xk : ℝ) (T S : Prop) (hdi : 0 ≤ di) (hxj0 : 0 ≤ xj)
    (hxk0 : 0 ≤ xk)
    (hj : dj ≤ xj + di) (hk : dk ≤ xk + di) (hxj : xj ≤ dj + di) (hxk : xk ≤ dk + di)
    (hT : T → dj ≤ dk) (hS : S → dk ≤ di) :
    dj - di ≤ (1 - if T ∧ S then 1 else 0) * min xj xk + (1 - if T then 1 else 0) * max (xj - xk) 0 ∧
    (if S then 1 else 0) * min xj xk + (if T then 1 else 0) * max (xj - xk) 0 ≤ 2 * di := by
  by_cases hT' : T <;> by_cases hS' : S
  · have h1 := hT hT'; have h2 := hS hS'
    simp only [hT', hS', and_self, if_true]
    constructor
    · linarith
    · rcases le_total xj xk with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
  · have h1 := hT hT'
    simp only [hT', hS', and_false, if_false, if_true]
    constructor
    · rcases le_total xj xk with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · rcases le_total xj xk with h | h
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
  · have h2 := hS hS'
    simp only [hT', hS', false_and, if_false, if_true]
    constructor
    · rcases le_total xj xk with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    · rcases le_total xj xk with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  · simp only [hT', hS', false_and, if_false]
    constructor
    · rcases le_total xj xk with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]; linarith
    · linarith

/-- The two-step metric lemma (covers Lemmas 4.6–4.8). -/
theorem two_step_metric [Nonempty V] (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ)
    (hd : IsPseudometric d) (hc : IsConsistent E d) (i j k : C) :
    socialCost d j - socialCost d i ≤
        (1 - voterFrac V (fun v => E.prefers v j k ∧ E.prefers v k i)) *
            min (d (Sum.inr j) (Sum.inr i)) (d (Sum.inr k) (Sum.inr i)) +
        (1 - voterFrac V (fun v => E.prefers v j k)) *
            max (d (Sum.inr j) (Sum.inr i) - d (Sum.inr k) (Sum.inr i)) 0 ∧
    voterFrac V (fun v => E.prefers v k i) *
            min (d (Sum.inr j) (Sum.inr i)) (d (Sum.inr k) (Sum.inr i)) +
        voterFrac V (fun v => E.prefers v j k) *
            max (d (Sum.inr j) (Sum.inr i) - d (Sum.inr k) (Sum.inr i)) 0 ≤
      2 * socialCost d i := by
  obtain ⟨hnn, hzero, hsymm, htri⟩ := hd
  set xj := d (Sum.inr j) (Sum.inr i)
  set xk := d (Sum.inr k) (Sum.inr i)
  set m := min xj xk
  set y := max (xj - xk) 0
  have hn := card_pos_real (V := V)
  have hv : ∀ v : V, _ := fun v =>
    two_step_voter (d (Sum.inr j) (Sum.inl v)) (d (Sum.inr k) (Sum.inl v))
      (d (Sum.inr i) (Sum.inl v)) xj xk (E.prefers v j k) (E.prefers v k i) (hnn _ _)
      (hnn _ _) (hnn _ _)
      (htri _ _ _) (htri _ _ _)
      (by have := htri (Sum.inr j) (Sum.inl v) (Sum.inr i)
          rw [hsymm (Sum.inl v) (Sum.inr i)] at this; exact this)
      (by have := htri (Sum.inr k) (Sum.inl v) (Sum.inr i)
          rw [hsymm (Sum.inl v) (Sum.inr i)] at this; exact this)
      (fun h => hc v j k h) (fun h => hc v k i h)
  unfold socialCost
  rw [voterFrac_eq_sum, voterFrac_eq_sum, voterFrac_eq_sum]
  constructor
  · rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ hn]
    calc ∑ v, (d (Sum.inr j) (Sum.inl v) - d (Sum.inr i) (Sum.inl v))
        ≤ ∑ v, ((1 - if E.prefers v j k ∧ E.prefers v k i then 1 else 0) * m +
            (1 - if E.prefers v j k then 1 else 0) * y) :=
          Finset.sum_le_sum (fun v _ => (hv v).1)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          field_simp
          ring
  · calc (∑ v, if E.prefers v k i then (1:ℝ) else 0) / ↑(Fintype.card V) * m +
          (∑ v, if E.prefers v j k then (1:ℝ) else 0) / ↑(Fintype.card V) * y
        = (∑ v, ((if E.prefers v k i then (1:ℝ) else 0) * m +
            (if E.prefers v j k then 1 else 0) * y)) / ↑(Fintype.card V) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (∑ v, 2 * d (Sum.inr i) (Sum.inl v)) / ↑(Fintype.card V) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => (hv v).2)) hn.le
      _ = _ := by rw [← Finset.mul_sum]; ring

/-- Lemma 4.8 for an arbitrary reference candidate `i`. -/
theorem cost_ratio [Nonempty V] (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ)
    (hd : IsPseudometric d) (hc : IsConsistent E d) (i j k : C) (θ l : ℝ) (hθ0 : 0 < θ) (hl0 : 0 ≤ l)
    (hl1 : 1 ≤ l * (1 / 2 - θ)) (hl2 : 1 - θ ≤ l * θ)
    (hjk : θ ≤ sPair E j k) (hki : 1 / 2 - θ ≤ sPair E k i) :
    socialCost d j ≤ (1 + 2 * l) * socialCost d i := by
  obtain ⟨h1, h2⟩ := two_step_metric E d hd hc i j k
  set xj := d (Sum.inr j) (Sum.inr i)
  set xk := d (Sum.inr k) (Sum.inr i)
  have hxj0 : 0 ≤ xj := hd.1 _ _
  have hxk0 : 0 ≤ xk := hd.1 _ _
  have hm0 : 0 ≤ min xj xk := le_min hxj0 hxk0
  have hy0 : 0 ≤ max (xj - xk) 0 := le_max_right _ _
  set a := voterFrac V (fun v => E.prefers v j k ∧ E.prefers v k i)
  set t := voterFrac V (fun v => E.prefers v j k)
  set s := voterFrac V (fun v => E.prefers v k i)
  have ha0 : 0 ≤ a := voterFrac_nonneg _
  -- m-term
  have hmterm : (1 - a) * min xj xk ≤ l * s * min xj xk := by
    by_cases hki' : k = i
    · have : min xj xk = 0 := by
        have : xk = 0 := by simp only [xk, hki']; exact hd.2.1 _
        rw [this]; exact le_antisymm (min_le_right _ _) (le_min hxj0 le_rfl)
      rw [this]; simp
    · have hs : s = sPair E k i := (sPair_of_ne E hki').symm
      have : 1 - a ≤ l * s := by
        have : a ≤ 1 := voterFrac_le_one _
        rw [hs]; nlinarith
      exact mul_le_mul_of_nonneg_right this hm0
  have hyterm : (1 - t) * max (xj - xk) 0 ≤ l * t * max (xj - xk) 0 := by
    by_cases hjk' : j = k
    · have : max (xj - xk) 0 = 0 := by simp [xj, xk, hjk']
      rw [this]; simp
    · have ht : t = sPair E j k := (sPair_of_ne E hjk').symm
      have : 1 - t ≤ l * t := by rw [ht]; nlinarith
      exact mul_le_mul_of_nonneg_right this hy0
  have h3 := mul_le_mul_of_nonneg_left h2 hl0
  linarith

/-- Theorem 4.1. -/
theorem support_ml_distortion :
    4 + Real.sqrt 17 < 8.124 ∧
      ∀ {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] (E : Election V C) (D : C → ℝ),
        IsMaximalLottery E D → ∀ jstar : C, 0 < D jstar →
          ∀ d : V ⊕ C → V ⊕ C → ℝ, IsPseudometric d → IsConsistent E d →
            ∀ i : C, socialCost d jstar ≤ (4 + Real.sqrt 17) * socialCost d i := by
  have hs17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have hslt : Real.sqrt 17 < 4.124 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsgt : 4 < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by linarith, ?_⟩
  intro V C _ _ _ E D hD jstar hj d hd hc i
  set θ := (5 - Real.sqrt 17) / 4
  set l := (3 + Real.sqrt 17) / 2
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 / 2 := by simp only [θ]; linarith
  obtain ⟨k, hjk, hki⟩ := two_step_path E D hD jstar hj i θ hθ0 hθ1
  have h := cost_ratio E d hd hc i jstar k θ l hθ0 (by simp only [l]; positivity)
    (by simp only [l, θ]; nlinarith) (by simp only [l, θ]; nlinarith) hjk hki
  have : 1 + 2 * l = 4 + Real.sqrt 17 := by simp only [l]; ring
  rwa [this] at h

end metric

end BoundedRandDistortion


namespace BoundedRandDistortion

lemma avg_between {C : Type*} [Fintype C] (I : Finset C) (D : C → ℝ) (hD : IsLottery D)
    (hsupp : ∀ c, D c ≠ 0 → c ∈ I) (f : C → ℝ) :
    (⨅ i : I, f (i : C)) ≤ ∑ c, D c * f c ∧ ∑ c, D c * f c ≤ ⨆ i : I, f (i : C) := by
  have hbdd : BddBelow (Set.range fun i : I => f (i : C)) := (Set.finite_range _).bddBelow
  have hbdd' : BddAbove (Set.range fun i : I => f (i : C)) := (Set.finite_range _).bddAbove
  constructor
  · calc (⨅ i : I, f (i : C)) = ∑ c, D c * (⨅ i : I, f (i : C)) := by
          rw [← Finset.sum_mul, hD.2, one_mul]
      _ ≤ ∑ c, D c * f c := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases h : D c = 0
          · rw [h]; simp
          · exact mul_le_mul_of_nonneg_left (ciInf_le hbdd ⟨c, hsupp c h⟩) (hD.1 c)
  · calc ∑ c, D c * f c ≤ ∑ c, D c * (⨆ i : I, f (i : C)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases h : D c = 0
          · rw [h]; simp
          · exact mul_le_mul_of_nonneg_left (le_ciSup hbdd' ⟨c, hsupp c h⟩) (hD.1 c)
      _ = ⨆ i : I, f (i : C) := by rw [← Finset.sum_mul, hD.2, one_mul]

lemma support_nonempty {C : Type*} [Fintype C] (I : Finset C) (D : C → ℝ) (hD : IsLottery D)
    (hsupp : ∀ c, D c ≠ 0 → c ∈ I) : Nonempty I := by
  by_contra h
  have : ∀ c, D c = 0 := by
    intro c; by_contra hc; exact h ⟨⟨c, hsupp c hc⟩⟩
  have h2 := hD.2
  simp [this] at h2

end BoundedRandDistortion

open BoundedRandDistortion in
theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (I : Finset C) (D : C → ℝ) (hD : IsLottery D)
    (hsupp : ∀ c, D c ≠ 0 → c ∈ I) (j : C) (hj : j ∉ I) :
    (sSetCand E I j ≤ ⨅ i : I, sPair E (i : C) j ∧
      ⨅ i : I, sPair E (i : C) j ≤ sLotCand E D j ∧
      sLotCand E D j ≤ ⨆ i : I, sPair E (i : C) j) ∧
    (sCandSet E j I ≤ ⨅ i : I, sPair E j (i : C) ∧
      ⨅ i : I, sPair E j (i : C) ≤ sCandLot E j D ∧
      sCandLot E j D ≤ ⨆ i : I, sPair E j (i : C)) := by
  haveI := support_nonempty I D hD hsupp
  have h1 := avg_between I D hD hsupp (fun c => sPair E c j)
  have h2 := avg_between I D hD hsupp (fun c => sPair E j c)
  have hne : ∀ i : I, (i : C) ≠ j := fun i h => hj (h ▸ i.2)
  refine ⟨⟨le_ciInf fun i => ?_, h1.1, h1.2⟩, ⟨le_ciInf fun i => ?_, h2.1, h2.2⟩⟩
  · rw [sPair_of_ne E (hne i)]
    exact voterFrac_mono fun v hv => hv i i.2
  · rw [sPair_of_ne E (Ne.symm (hne i))]
    exact voterFrac_mono fun v hv => hv i i.2
