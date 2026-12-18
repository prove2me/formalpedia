-- Prove2me | solution 1 for BoundedRandDistortion.theorem_7_6_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:29:07.428476+00:00
-- url     : https://prove2.me/submissions/241c4050-d5b8-445c-9bb8-b6c224e7223f

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery
import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_29.hex_5a.Def_BoundedRandDistortion_IsRepApxPrunedLottery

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


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped Classical BigOperators
open MeasureTheory Set

namespace BoundedRandDistortion

section steps

/-- The step function `t ↦ 1[t < a]`. -/
noncomputable def stepFn (a t : ℝ) : ℝ := if t < a then 1 else 0

lemma stepFn_eq_indicator (a : ℝ) : stepFn a = (Iio a).indicator (fun _ => (1 : ℝ)) := by
  funext t; simp [stepFn, Set.indicator, Set.mem_Iio]

lemma stepFn_nonneg (a t : ℝ) : 0 ≤ stepFn a t := by unfold stepFn; split_ifs <;> norm_num

lemma stepFn_le_one (a t : ℝ) : stepFn a t ≤ 1 := by unfold stepFn; split_ifs <;> norm_num

lemma stepFn_integrableOn (a : ℝ) : IntegrableOn (stepFn a) (Ioi 0) := by
  rw [stepFn_eq_indicator, IntegrableOn, integrable_indicator_iff measurableSet_Iio]
  refine integrableOn_const (hs := ?_) (hC := by simp)
  rw [Measure.restrict_apply measurableSet_Iio]
  refine ne_top_of_le_ne_top (measure_Ioo_lt_top (a := (0 : ℝ)) (b := a)).ne
    (measure_mono ?_)
  intro t ht; exact ⟨ht.2, ht.1⟩

lemma stepFn_integral (a : ℝ) : ∫ t in Ioi 0, stepFn a t = max a 0 := by
  rw [stepFn_eq_indicator, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, setIntegral_const]
  have : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by ext t; simp [and_comm]
  rw [this, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal']

lemma combo_integrableOn {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    IntegrableOn (fun t => ∑ k ∈ s, w k * stepFn (a k) t) (Ioi 0) :=
  integrable_finsetSum _ (fun k _ => (stepFn_integrableOn (a k)).const_mul (w k))

lemma combo_integral {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    ∫ t in Ioi 0, ∑ k ∈ s, w k * stepFn (a k) t = ∑ k ∈ s, w k * max (a k) 0 := by
  rw [integral_finsetSum _ (fun k _ => (stepFn_integrableOn (a k)).const_mul (w k))]
  apply Finset.sum_congr rfl; intro k _
  rw [integral_const_mul, stepFn_integral]

/-- Pointwise inequalities between step-function combinations integrate. -/
lemma combo_le {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (w a : ι → ℝ) (u b : κ → ℝ)
    (c M g N : ℝ)
    (h : ∀ t, 0 < t → ∑ k ∈ s, w k * stepFn (a k) t ≤
      ∑ k ∈ s', u k * stepFn (b k) t + c * stepFn M t - g * stepFn N t) :
    ∑ k ∈ s, w k * max (a k) 0 ≤ ∑ k ∈ s', u k * max (b k) 0 + c * max M 0 - g * max N 0 := by
  have hL := combo_integrableOn s w a
  have hR1 := combo_integrableOn s' u b
  have hR2 := (stepFn_integrableOn M).const_mul c
  have hR3 := (stepFn_integrableOn N).const_mul g
  have hA : IntegrableOn (fun t => ∑ k ∈ s', u k * stepFn (b k) t + c * stepFn M t) (Ioi 0) :=
    hR1.add hR2
  have hB : IntegrableOn
      (fun t => ∑ k ∈ s', u k * stepFn (b k) t + c * stepFn M t - g * stepFn N t) (Ioi 0) :=
    hA.sub hR3
  have := setIntegral_mono_on hL hB measurableSet_Ioi (fun t ht => h t ht)
  rw [combo_integral, integral_sub hA hR3, integral_add hR1 hR2, combo_integral,
    integral_const_mul, integral_const_mul, stepFn_integral, stepFn_integral] at this
  exact this

end steps

section reduction

variable {V C : Type*} [Fintype V] [Fintype C]

/-- `ℓ(D,t) = ∑_j D(j) s_{I_t ≻ j}` for the threshold vector `x`. -/
noncomputable def ellX (E : Election V C) (x : C → ℝ) (D : C → ℝ) (t : ℝ) : ℝ :=
  ∑ j, D j * voterFrac V (fun v => ∀ c, x c ≤ t → E.prefers v c j)

/-- `r(t)`: the fraction of voters ranking some `a` above some `b` with `x_a - x_b > t`. -/
noncomputable def rrX (E : Election V C) (x : C → ℝ) (t : ℝ) : ℝ :=
  voterFrac V (fun v => ∃ a b, E.prefers v a b ∧ t < x a - x b)

lemma delta_nonempty (E : Election V C) (j : C) (v : V) :
    (Finset.univ.filter (fun c => ¬ E.prefers v c j)).Nonempty :=
  ⟨j, by simp [pref_irrefl]⟩

/-- `Δ_{jv} = min { x_c : ¬ c ≻_v j }`. -/
noncomputable def Delta (E : Election V C) (x : C → ℝ) (j : C) (v : V) : ℝ :=
  (Finset.univ.filter (fun c => ¬ E.prefers v c j)).inf' (delta_nonempty E j v) x

lemma cond_iff_lt_Delta (E : Election V C) (x : C → ℝ) (j : C) (v : V) (t : ℝ) :
    (∀ c, x c ≤ t → E.prefers v c j) ↔ t < Delta E x j v := by
  unfold Delta
  rw [Finset.lt_inf'_iff]
  constructor
  · intro h c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_contra hh; push Not at hh
    exact hc (h c hh)
  · intro h c hc
    by_contra hh
    have := h c (by simp [hh])
    linarith

lemma voterFrac_eq_step [Nonempty V] (E : Election V C) (x : C → ℝ) (j : C) (t : ℝ) :
    voterFrac V (fun v => ∀ c, x c ≤ t → E.prefers v c j) =
      ∑ v, (1 / (Fintype.card V : ℝ)) * stepFn (Delta E x j v) t := by
  rw [voterFrac_eq_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  unfold stepFn
  by_cases h : ∀ c, x c ≤ t → E.prefers v c j
  · rw [if_pos h, if_pos ((cond_iff_lt_Delta E x j v t).1 h)]; ring
  · rw [if_neg h, if_neg (fun h' => h ((cond_iff_lt_Delta E x j v t).2 h'))]; ring

lemma ellX_eq_step [Nonempty V] (E : Election V C) (x : C → ℝ) (D : C → ℝ) (t : ℝ) :
    ellX E x D t = ∑ p : C × V, (D p.1 / (Fintype.card V : ℝ)) * stepFn (Delta E x p.1 p.2) t := by
  unfold ellX
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [voterFrac_eq_step, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _; ring

/-- The reference distances of a pseudometric: `x_c = d(c, i)`. -/
def xOf (d : V ⊕ C → V ⊕ C → ℝ) (i : C) : C → ℝ := fun c => d (Sum.inr c) (Sum.inr i)

lemma rrX_le_step [Nonempty V] (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ)
    (hd : IsPseudometric d) (hc : IsConsistent E d) (i : C) (t : ℝ) :
    rrX E (xOf d i) t ≤
      ∑ v, (1 / (Fintype.card V : ℝ)) * stepFn (2 * d (Sum.inr i) (Sum.inl v)) t := by
  unfold rrX
  calc voterFrac V (fun v => ∃ a b, E.prefers v a b ∧ t < xOf d i a - xOf d i b)
      ≤ voterFrac V (fun v => t < 2 * d (Sum.inr i) (Sum.inl v)) := by
        apply voterFrac_mono
        rintro v ⟨a, b, hab, ht⟩
        obtain ⟨hnn, hzero, hsymm, htri⟩ := hd
        have h1 : xOf d i a ≤ d (Sum.inr a) (Sum.inl v) + d (Sum.inr i) (Sum.inl v) := by
          have := htri (Sum.inr a) (Sum.inl v) (Sum.inr i)
          rw [hsymm (Sum.inl v) (Sum.inr i)] at this; exact this
        have h2 : d (Sum.inr b) (Sum.inl v) ≤ xOf d i b + d (Sum.inr i) (Sum.inl v) :=
          htri _ _ _
        have h3 := hc v a b hab
        unfold xOf at *
        linarith
    _ = _ := by
        rw [voterFrac_eq_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro v _
        unfold stepFn; split_ifs <;> ring

lemma delta_le_Delta (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d)
    (hc : IsConsistent E d) (i j : C) (v : V) :
    d (Sum.inr j) (Sum.inl v) - d (Sum.inr i) (Sum.inl v) ≤ Delta E (xOf d i) j v := by
  unfold Delta
  apply Finset.le_inf'
  intro c hcm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcm
  obtain ⟨hnn, hzero, hsymm, htri⟩ := hd
  have h2 : d (Sum.inr c) (Sum.inl v) ≤ xOf d i c + d (Sum.inr i) (Sum.inl v) := htri _ _ _
  by_cases hcj : c = j
  · subst hcj; linarith
  · have := hc v j c ((pref_not_iff E v hcj).1 hcm)
    linarith

lemma expectedCost_sub [Nonempty V] (d : V ⊕ C → V ⊕ C → ℝ) (D : C → ℝ) (hD : IsLottery D)
    (i : C) :
    expectedCost d D - socialCost d i =
      ∑ p : C × V, (D p.1 / (Fintype.card V : ℝ)) *
        (d (Sum.inr p.1) (Sum.inl p.2) - d (Sum.inr i) (Sum.inl p.2)) := by
  have hn := card_pos_real (V := V)
  unfold expectedCost
  rw [Fintype.sum_prod_type]
  have : socialCost d i = ∑ j, D j * socialCost d i := by rw [← Finset.sum_mul, hD.2, one_mul]
  rw [this, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  unfold socialCost
  rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib, mul_div_assoc', Finset.mul_sum,
    Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

/-- The master inequality (relaxed Theorem 2.8): a pointwise bound
`ℓ(D,t) ≤ λ r(t) + c·1[t<M] - g·1[t<N]` for `t > 0` gives
`E_D[SC] - SC(i) ≤ 2λ SC(i) + c M⁺ - g N⁺`. -/
theorem master [Nonempty V] (E : Election V C) (d : V ⊕ C → V ⊕ C → ℝ)
    (hd : IsPseudometric d) (hc : IsConsistent E d) (i : C) (D : C → ℝ) (hD : IsLottery D)
    (lam cc M g N : ℝ) (hlam : 0 ≤ lam)
    (h : ∀ t, 0 < t → ellX E (xOf d i) D t ≤
      lam * rrX E (xOf d i) t + cc * stepFn M t - g * stepFn N t) :
    expectedCost d D - socialCost d i ≤
      lam * (2 * socialCost d i) + cc * max M 0 - g * max N 0 := by
  have hn := card_pos_real (V := V)
  have key := combo_le (Finset.univ : Finset (C × V)) (Finset.univ : Finset V)
    (fun p => D p.1 / (Fintype.card V : ℝ)) (fun p => Delta E (xOf d i) p.1 p.2)
    (fun _ => lam * (1 / (Fintype.card V : ℝ))) (fun v => 2 * d (Sum.inr i) (Sum.inl v))
    cc M g N (by
      intro t ht
      rw [← ellX_eq_step]
      refine le_trans (h t ht) ?_
      have := mul_le_mul_of_nonneg_left (rrX_le_step E d hd hc i t) hlam
      rw [Finset.mul_sum] at this
      have e : ∀ v : V, lam * (1 / (Fintype.card V : ℝ) *
          stepFn (2 * d (Sum.inr i) (Sum.inl v)) t) =
          lam * (1 / (Fintype.card V : ℝ)) * stepFn (2 * d (Sum.inr i) (Sum.inl v)) t := by
        intro v; ring
      simp only [e] at this
      linarith)
  rw [expectedCost_sub d D hD i]
  calc ∑ p : C × V, (D p.1 / (Fintype.card V : ℝ)) *
        (d (Sum.inr p.1) (Sum.inl p.2) - d (Sum.inr i) (Sum.inl p.2))
      ≤ ∑ p : C × V, (D p.1 / (Fintype.card V : ℝ)) * max (Delta E (xOf d i) p.1 p.2) 0 := by
        apply Finset.sum_le_sum; intro p _
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hD.1 _) hn.le)
        exact le_trans (delta_le_Delta E d hd hc i p.1 p.2) (le_max_left _ _)
    _ ≤ _ := key
    _ = _ := by
        congr 2
        rw [← Finset.mul_sum]
        unfold socialCost
        have : ∀ v : V, max (2 * d (Sum.inr i) (Sum.inl v)) 0 = 2 * d (Sum.inr i) (Sum.inl v) :=
          fun v => max_eq_left (by linarith [hd.1 (Sum.inr i) (Sum.inl v)])
        simp only [this]
        simp only [← Finset.mul_sum]
        ring

end reduction

section mlpoint

variable {V C : Type*} [Fintype V] [Fintype C]

lemma voterFrac_false (P : V → Prop) (h : ∀ v, ¬ P v) : voterFrac V P = 0 := by
  rw [voterFrac_eq_sum]; simp [h]

lemma sCandLot_eq_split (E : Election V C) (a : C) (D : C → ℝ) (I : Finset C) :
    sCandLot E a D = ∑ c ∈ I, D c * sPair E a c +
      ∑ c ∈ Finset.univ.filter (fun c => c ∉ I), D c * sPair E a c := by
  unfold sCandLot
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => c ∈ I)]
  congr 1
  apply Finset.sum_congr (by ext c; simp) (fun _ _ => rfl)

/-- Lemma 5.2 (relaxed, all `t ≥ 0`): for a lottery `D` with `s_{a≻D} ≤ 1/2+ε²` for every `a`,
`ℓ(D,t) ≤ 1/2 + 2ε` and `ℓ(D,t) ≤ r(t) + 2ε`. -/
theorem ml_pointwise [Nonempty V] (E : Election V C) (x : C → ℝ) (i : C) (hxi : x i = 0)
    (D : C → ℝ) (hL : IsLottery D) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrep : ∀ a, sCandLot E a D ≤ 1 / 2 + ε ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    ellX E x D t ≤ 1 / 2 + 2 * ε ∧ ellX E x D t ≤ rrX E x t + 2 * ε := by
  set I := Finset.univ.filter (fun c => x c ≤ t)
  set J := Finset.univ.filter (fun c => ¬ x c ≤ t)
  have hdisj : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
  have hcov : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
  set sI : C → ℝ := fun j => voterFrac V (fun v => ∀ c, x c ≤ t → E.prefers v c j)
  set PI := ∑ c ∈ I, D c
  set PJ := ∑ c ∈ J, D c
  have hPIJ : PI + PJ = 1 := by
    simp only [PI, PJ]; rw [← Finset.sum_union hdisj, hcov]; exact hL.2
  have hPI0 : 0 ≤ PI := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hPJ0 : 0 ≤ PJ := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hiI : i ∈ I := by simp [I, hxi, ht]
  have hsI0 : ∀ j ∈ I, sI j = 0 := by
    intro j hj
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact voterFrac_false _ (fun v h => pref_irrefl E v j (h j hj))
  have hsI_le : ∀ c ∈ I, ∀ j ∈ J, sI j ≤ sPair E c j := by
    intro c hc j hj
    simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hc hj
    have hcj : c ≠ j := by rintro rfl; exact hj hc
    rw [sPair_of_ne E hcj]
    exact voterFrac_mono (fun v h => h c hc)
  have hsInn : ∀ j, 0 ≤ sI j := fun j => voterFrac_nonneg _
  have hsI1 : ∀ j, sI j ≤ 1 := fun j => voterFrac_le_one _
  have hell : ellX E x D t = ∑ j ∈ J, D j * sI j := by
    unfold ellX
    rw [← hcov, Finset.sum_union hdisj]
    have : ∑ j ∈ I, D j * sI j = 0 := Finset.sum_eq_zero (fun j hj => by rw [hsI0 j hj, mul_zero])
    simp only [sI] at this
    rw [this, zero_add]
  have hrr : ∀ c ∈ J, sPair E c i ≤ rrX E x t := by
    intro c hc
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    have hci : c ≠ i := by rintro rfl; linarith
    rw [sPair_of_ne E hci]
    exact voterFrac_mono (fun v h => ⟨c, i, h, by rw [hxi]; linarith⟩)
  have hrr0 : 0 ≤ rrX E x t := voterFrac_nonneg _
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  -- block sums
  set MIJ := ∑ c ∈ I, ∑ j ∈ J, D c * D j * sPair E c j
  have hMIJ : MIJ ≤ PI * PJ / 2 + PI * ε ^ 2 := by
    have h1 : ∑ c ∈ I, D c * sCandLot E c D ≤ ∑ c ∈ I, D c * (1 / 2 + ε ^ 2) := by
      apply Finset.sum_le_sum; intro c _; exact mul_le_mul_of_nonneg_left (hrep c) (hL.1 c)
    have h2 : ∑ c ∈ I, D c * sCandLot E c D =
        ∑ c ∈ I, ∑ b ∈ I, D c * D b * sPair E c b + MIJ := by
      simp only [MIJ]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      unfold sCandLot
      rw [Finset.mul_sum, ← hcov, Finset.sum_union hdisj]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring
    rw [h2, blockSum_self, ← Finset.sum_mul] at h1
    have : PJ = 1 - PI := by linarith
    rw [this]; simp only [PI] at *; nlinarith
  by_cases hcase : PJ ≤ ε
  · have : ellX E x D t ≤ PJ := by
      rw [hell]
      apply Finset.sum_le_sum; intro j _
      calc D j * sI j ≤ D j * 1 := mul_le_mul_of_nonneg_left (hsI1 j) (hL.1 j)
        _ = D j := mul_one _
    constructor <;> linarith
  push Not at hcase
  by_cases hPI : PI = 0
  · have hDI : ∀ c ∈ I, D c = 0 := by
      intro c hc
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hL.1 c)).1 hPI c hc
    have h1 : ellX E x D t ≤ sCandLot E i D := by
      rw [hell, sCandLot_eq_split E i D J]
      have : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c => c ∉ J), D c * sPair E i c :=
        Finset.sum_nonneg (fun c _ => mul_nonneg (hL.1 c) (sPair_nonneg E i c))
      have : ∑ j ∈ J, D j * sI j ≤ ∑ c ∈ J, D c * sPair E i c := by
        apply Finset.sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_left (hsI_le i hiI j hj) (hL.1 j)
      linarith
    have h2 : 1 - sCandLot E i D ≤ rrX E x t := by
      have hPJ1 : PJ = 1 := by linarith
      have e1 : rrX E x t = ∑ c ∈ J, D c * rrX E x t := by
        rw [← Finset.sum_mul]; simp only [PJ] at hPJ1; rw [hPJ1, one_mul]
      have e2 : 1 - sCandLot E i D = ∑ c ∈ J, D c * sPair E c i := by
        rw [← sLotCand_eq E D hL]
        unfold sLotCand
        rw [← hcov, Finset.sum_union hdisj]
        have : ∑ c ∈ I, D c * sPair E c i = 0 :=
          Finset.sum_eq_zero (fun c hc => by rw [hDI c hc, zero_mul])
        rw [this, zero_add]
      rw [e1, e2]
      apply Finset.sum_le_sum; intro c hc
      exact mul_le_mul_of_nonneg_left (hrr c hc) (hL.1 c)
    have h3 := hrep i
    constructor <;> nlinarith
  · have hPIpos : 0 < PI := lt_of_le_of_ne hPI0 (Ne.symm hPI)
    -- (i) PI * ℓ ≤ MIJ
    have hi : PI * ellX E x D t ≤ MIJ := by
      rw [hell, Finset.mul_sum]
      simp only [MIJ]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro j hj
      have : PI * sI j ≤ ∑ c ∈ I, D c * sPair E c j := by
        simp only [PI]; rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro c hc
        exact mul_le_mul_of_nonneg_left (hsI_le c hc j hj) (hL.1 c)
      calc PI * (D j * sI j) = D j * (PI * sI j) := by ring
        _ ≤ D j * ∑ c ∈ I, D c * sPair E c j := mul_le_mul_of_nonneg_left this (hL.1 j)
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
    have hell1 : ellX E x D t ≤ PJ / 2 + ε ^ 2 := by
      by_contra hh; push Not at hh
      have : PI * (PJ / 2 + ε ^ 2) < PI * ellX E x D t := mul_lt_mul_of_pos_left hh hPIpos
      linarith
    -- (iii) triangle
    set W := ∑ c ∈ J, D c * sPair E c i
    have hW : PJ * (1 / 2 - ε ^ 2) ≤ MIJ + W := by
      have hs : 1 / 2 - ε ^ 2 ≤ ∑ c ∈ I, D c * sPair E c i + W := by
        have := sLotCand_eq E D hL i
        have e : sLotCand E D i = ∑ c ∈ I, D c * sPair E c i + W := by
          unfold sLotCand; rw [← hcov, Finset.sum_union hdisj]
        linarith [hrep i]
      have htri : PJ * ∑ c ∈ I, D c * sPair E c i ≤ MIJ + PI * W := by
        have e1 : PJ * ∑ c ∈ I, D c * sPair E c i =
            ∑ c ∈ I, ∑ j ∈ J, D c * D j * sPair E c i := by
          simp only [PJ]; rw [Finset.sum_mul_sum, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro j _; ring
        have e2 : PI * W = ∑ c ∈ I, ∑ j ∈ J, D c * D j * sPair E j i := by
          simp only [PI, W]; rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro j _; ring
        rw [e1, e2]; simp only [MIJ]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro c _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro j _
        have := sPair_triangle E c i j
        have hcj := mul_nonneg (hL.1 c) (hL.1 j)
        nlinarith
      have e3 : PJ * (∑ c ∈ I, D c * sPair E c i + W) = PJ * ∑ c ∈ I, D c * sPair E c i + PJ * W :=
        by ring
      have := mul_le_mul_of_nonneg_left hs hPJ0
      have e4 : PI * W + PJ * W = W := by rw [← add_mul, hPIJ, one_mul]
      linarith
    have hPJrr : W ≤ PJ * rrX E x t := by
      simp only [W, PJ]; rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro c hc
      exact mul_le_mul_of_nonneg_left (hrr c hc) (hL.1 c)
    have hrr2 : PJ / 2 - ε ≤ rrX E x t := by
      have hPJpos : 0 < PJ := lt_of_le_of_lt hε0 hcase
      have h1 : PJ * (PJ / 2 - ε) ≤ PJ * rrX E x t := by
        have : PI = 1 - PJ := by linarith
        rw [this] at hMIJ
        nlinarith
      exact le_of_mul_le_mul_left h1 hPJpos
    have hPJ1 : PJ ≤ 1 := by linarith
    constructor <;> nlinarith

lemma ellX_tail (E : Election V C) (x : C → ℝ) (D : C → ℝ) (t : ℝ)
    (h : ∀ j, D j ≠ 0 → x j ≤ t) : ellX E x D t = 0 := by
  unfold ellX
  apply Finset.sum_eq_zero; intro j _
  by_cases hj : D j = 0
  · rw [hj, zero_mul]
  · rw [voterFrac_false _ (fun v hv => pref_irrefl E v j (hv j (h j hj))), mul_zero]

lemma xOf_le_sc [Nonempty V] (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (i j : C) :
    xOf d i j ≤ socialCost d j + socialCost d i := by
  have hn := card_pos_real (V := V)
  unfold socialCost xOf
  rw [← add_div, le_div_iff₀ hn, ← Finset.sum_add_distrib]
  have : ∀ v : V, d (Sum.inr j) (Sum.inr i) ≤
      d (Sum.inr j) (Sum.inl v) + d (Sum.inr i) (Sum.inl v) := by
    intro v
    have := hd.2.2.2 (Sum.inr j) (Sum.inl v) (Sum.inr i)
    rwa [hd.2.2.1 (Sum.inl v) (Sum.inr i)] at this
  calc d (Sum.inr j) (Sum.inr i) * ↑(Fintype.card V)
      = ∑ _v : V, d (Sum.inr j) (Sum.inr i) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun v _ => this v)

lemma socialCost_nonneg (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (i : C) :
    0 ≤ socialCost d i := by
  unfold socialCost
  exact div_nonneg (Finset.sum_nonneg (fun v _ => hd.1 _ _)) (Nat.cast_nonneg _)

/-- Theorem 5.1, sharpened constant: an `ε²`-RepApx Maximal Lottery has distortion at most
`3 + 2(5+√17) ε`. -/
theorem repapx_ml_bound [Nonempty V] (E : Election V C) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hc : IsConsistent E d) (i : C) :
    expectedCost d D ≤ (3 + 2 * (5 + Real.sqrt 17) * ε) * socialCost d i := by
  obtain ⟨hL, ⟨DML, hML, hsupp⟩, hrep⟩ := hD
  set M := (5 + Real.sqrt 17) * socialCost d i
  have hSC := socialCost_nonneg d hd i
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ t, 0 < t → ellX E (xOf d i) D t ≤
      1 * rrX E (xOf d i) t + (2 * ε) * stepFn M t - 0 * stepFn 0 t := by
    intro t ht
    have hxi : xOf d i i = 0 := hd.2.1 _
    obtain ⟨_, h2⟩ := ml_pointwise E (xOf d i) i hxi D hL ε hε0 hε1 hrep t ht.le
    by_cases htM : t < M
    · simp only [stepFn, if_pos htM]; linarith
    · push Not at htM
      have : ellX E (xOf d i) D t = 0 := by
        apply ellX_tail
        intro j hj
        have hjpos : 0 < DML j := by
          rcases lt_or_eq_of_le (((isMaximalLottery_iff E DML).1 hML).1.1 j) with h | h
          · exact h
          · exact absurd h.symm (hsupp j hj)
        have h1 := (support_ml_distortion.2 E DML hML j hjpos d hd hc i)
        have h2 := xOf_le_sc d hd i j
        simp only [M] at htM
        linarith
      rw [this]
      have : 0 ≤ rrX E (xOf d i) t := by unfold rrX; exact voterFrac_nonneg _
      simp only [stepFn]; split_ifs <;> linarith
  have key := master E d hd hc i D hL 1 (2 * ε) M 0 0 zero_le_one hpt
  rw [max_eq_left hM0] at key
  simp only [M] at key
  nlinarith

end mlpoint

end BoundedRandDistortion


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped Classical BigOperators

namespace BoundedRandDistortion

section stable

variable {V C : Type*} [Fintype V] [Fintype C]

lemma multisetBeats_nonneg (E : Election V C) (v : V) (A B : Multiset C) :
    0 ≤ multisetBeats E v A B := by
  unfold multisetBeats
  apply Finset.sum_nonneg; intro x _
  split_ifs <;> positivity

lemma multisetBeats_single_top (E : Election V C) (v : V) (a : C) (M : Multiset C)
    (h : ∀ y ∈ M, E.prefers v a y) : multisetBeats E v {a} M = 1 := by
  have haM : a ∉ M := fun ha => pref_irrefl E v a (h a ha)
  unfold multisetBeats
  rw [Finset.sum_eq_single a]
  · have htop : IsTopOf E v a ({a} + M) := by
      refine ⟨by simp, fun y hy hya => ?_⟩
      rcases Multiset.mem_add.1 hy with hy | hy
      · exact absurd (Multiset.mem_singleton.1 hy) hya
      · exact h y hy
    rw [if_pos htop, Multiset.count_singleton_self, Multiset.count_eq_zero.2 haM]
    norm_num
  · intro x _ hxa
    rw [if_neg]
    rintro ⟨hx, hall⟩
    have h1 := hall a (by simp) (Ne.symm hxa)
    rcases Multiset.mem_add.1 hx with hx | hx
    · exact hxa (Multiset.mem_singleton.1 hx)
    · exact pref_asymm E v (h x hx) h1
  · intro h'; exact absurd (Finset.mem_univ a) h'

lemma drawProb_nonneg (D : C → ℝ) (hD : ∀ c, 0 ≤ D c) {k : ℕ} (c : Fin k → C) :
    0 ≤ drawProb D c := Finset.prod_nonneg (fun i _ => hD (c i))

/-- Lemma 6.5 (unnormalised): `s_{a≻J} · P(J)^k ≤ Pr_v[a ≻_v D^k]` for `a ∉ J`. -/
theorem mass_bound [Nonempty V] (E : Election V C) (k : ℕ) (D : C → ℝ) (hD : ∀ c, 0 ≤ D c)
    (J : Finset C) (a : C) (ha : a ∉ J) :
    sCandSet E a J * mass D J ^ k ≤ probBeatsDraws E k a D := by
  have hn := card_pos_real (V := V)
  unfold probBeatsDraws sCandSet
  rw [voterFrac_eq_sum, div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hn.le
  apply Finset.sum_le_sum; intro v _
  by_cases hv : ∀ i ∈ J, E.prefers v a i
  · rw [if_pos hv, one_mul]
    have hsub : Fintype.piFinset (fun _ : Fin k => J) ⊆ Finset.univ := Finset.subset_univ _
    calc mass D J ^ k = ∑ c ∈ Fintype.piFinset (fun _ : Fin k => J), drawProb D c := by
          unfold mass drawProb; rw [Finset.sum_pow']
      _ = ∑ c ∈ Fintype.piFinset (fun _ : Fin k => J),
            drawProb D c * multisetBeats E v {a} (drawsMultiset c) := by
          apply Finset.sum_congr rfl; intro c hc
          rw [Fintype.mem_piFinset] at hc
          rw [multisetBeats_single_top, mul_one]
          intro y hy
          unfold drawsMultiset at hy
          obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hy
          exact hv _ (hc i)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ =>
            mul_nonneg (drawProb_nonneg D hD c) (multisetBeats_nonneg E v _ _))
  · rw [if_neg hv, zero_mul]
    exact Finset.sum_nonneg (fun c _ =>
      mul_nonneg (drawProb_nonneg D hD c) (multisetBeats_nonneg E v _ _))

lemma rr_ge_compl [Nonempty V] (E : Election V C) (x : C → ℝ) (j : C) (hxj : x j = 0) (t : ℝ)
    (ht : 0 ≤ t) :
    1 - sCandSet E j (Finset.univ.filter (fun c => ¬ x c ≤ t)) ≤ rrX E x t := by
  have h := voterFrac_add_not (V := V) (fun v => ∃ a b, E.prefers v a b ∧ t < x a - x b)
  have h2 : voterFrac V (fun v => ¬ ∃ a b, E.prefers v a b ∧ t < x a - x b) ≤
      sCandSet E j (Finset.univ.filter (fun c => ¬ x c ≤ t)) := by
    apply voterFrac_mono
    intro v hv c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    have hcj : c ≠ j := by rintro rfl; linarith
    rcases pref_total E v hcj with h1 | h1
    · exact absurd ⟨c, j, h1, by rw [hxj]; linarith⟩ hv
    · exact h1
  unfold rrX; linarith

/-- Lemma 6.3 (relaxed, pointwise in `t`): on a profile with `s_{a≻b} ≤ θ` for all `a,b`, a lottery
with `Pr_v[a ≻_v D^k] ≤ A` for all `a` and a feasible `λ` satisfies `ℓ(D,t) ≤ λ r(t)`. -/
theorem regular_pointwise [Nonempty V] (E : Election V C) (x : C → ℝ) (j : C) (hxj : x j = 0)
    (D : C → ℝ) (hL : IsLottery D) (k : ℕ) (A θ lam : ℝ) (hlam : 0 ≤ lam)
    (hreg : ∀ a b, sPair E a b ≤ θ) (hpb : ∀ a, probBeatsDraws E k a D ≤ A)
    (hfeas : ∀ p : ℝ, 0 < p → p ≤ 1 → θ * p ≤ lam * (1 - θ) ∨ θ * p ≤ lam * (1 - A * (p ^ k)⁻¹))
    (t : ℝ) (ht : 0 ≤ t) : ellX E x D t ≤ lam * rrX E x t := by
  set I := Finset.univ.filter (fun c => x c ≤ t)
  set J := Finset.univ.filter (fun c => ¬ x c ≤ t)
  have hdisj : Disjoint I J := Finset.disjoint_filter_filter_not _ _ _
  have hcov : I ∪ J = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hjI : j ∈ I := by simp [I, hxj, ht]
  have hjJ : j ∉ J := by simp [J, hxj, ht]
  set PJ := mass D J
  have hPJ0 : 0 ≤ PJ := Finset.sum_nonneg (fun c _ => hL.1 c)
  have hPJ1 : PJ ≤ 1 := by
    rw [← hL.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hL.1 c)
  have hell : ellX E x D t ≤ θ * PJ := by
    unfold ellX
    rw [← hcov, Finset.sum_union hdisj]
    have h0 : ∑ c ∈ I, D c * voterFrac V (fun v => ∀ c', x c' ≤ t → E.prefers v c' c) = 0 := by
      apply Finset.sum_eq_zero; intro c hc
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [voterFrac_false _ (fun v h => pref_irrefl E v c (h c hc)), mul_zero]
    rw [h0, zero_add]
    simp only [PJ, mass]; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro c hc
    have hcj : j ≠ c := by rintro rfl; exact hjJ hc
    have : voterFrac V (fun v => ∀ c', x c' ≤ t → E.prefers v c' c) ≤ θ := by
      calc _ ≤ voterFrac V (fun v => E.prefers v j c) := voterFrac_mono (fun v h => h j (by
              simp [hxj, ht]))
        _ = sPair E j c := (sPair_of_ne E hcj).symm
        _ ≤ θ := hreg j c
    nlinarith [hL.1 c]
  have hr := rr_ge_compl E x j hxj t ht
  have hrr0 : 0 ≤ rrX E x t := voterFrac_nonneg _
  rcases hPJ0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at hell; nlinarith
  · rcases hfeas PJ hpos hPJ1 with h1 | h1
    · obtain ⟨c, hc, _⟩ := exists_pos_of_sum_pos hpos
      have hcj : j ≠ c := by rintro rfl; exact hjJ hc
      have : sCandSet E j J ≤ θ := by
        calc sCandSet E j J ≤ voterFrac V (fun v => E.prefers v j c) :=
              voterFrac_mono (fun v h => h c hc)
          _ = sPair E j c := (sPair_of_ne E hcj).symm
          _ ≤ θ := hreg j c
      nlinarith
    · have h65 := mass_bound E k D hL.1 J j hjJ
      have hpk : 0 < PJ ^ k := pow_pos hpos k
      have : sCandSet E j J ≤ A * (PJ ^ k)⁻¹ := by
        rw [le_mul_inv_iff₀ hpk]; linarith [hpb j]
      nlinarith

end stable

section restrict

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The pseudometric on `V ⊔ S` induced by `d`. -/
def restrictMetric (S : Finset C) (d : V ⊕ C → V ⊕ C → ℝ) : V ⊕ S → V ⊕ S → ℝ :=
  fun a b => d (Sum.map id Subtype.val a) (Sum.map id Subtype.val b)

lemma restrictMetric_pseudo (S : Finset C) (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) :
    IsPseudometric (restrictMetric S d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  exact ⟨fun _ _ => h1 _ _, fun _ => h2 _, fun _ _ => h3 _ _, fun _ _ _ => h4 _ _ _⟩

lemma restrictMetric_cons (E : Election V C) (S : Finset C) (d : V ⊕ C → V ⊕ C → ℝ)
    (hc : IsConsistent E d) : IsConsistent (E.restrict S) (restrictMetric S d) := by
  intro v a b h
  exact hc v a.1 b.1 h

lemma restrict_socialCost (S : Finset C) (d : V ⊕ C → V ⊕ C → ℝ) (s : S) :
    socialCost (restrictMetric S d) s = socialCost d s.1 := rfl

lemma restrict_expectedCost (S : Finset C) (d : V ⊕ C → V ⊕ C → ℝ) (q : S → ℝ) :
    expectedCost (restrictMetric S d) q = expectedCost d (pushLottery S q) := by
  unfold expectedCost
  simp only [restrict_socialCost]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl; intro s _
    simp [pushLottery, s.2]
  · intro c _ hc
    simp [pushLottery, hc]

lemma restrict_sPair (E : Election V C) (S : Finset C) (a b : S) (h : a ≠ b) :
    sPair (E.restrict S) a b = sPair E a.1 b.1 := by
  rw [sPair_of_ne _ h, sPair_of_ne E (fun h' => h (Subtype.ext h'))]
  rfl

lemma sc_le_add [Nonempty V] (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (i j : C) :
    socialCost d j ≤ socialCost d i + xOf d i j := by
  have hn := card_pos_real (V := V)
  unfold socialCost xOf
  rw [div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn]
  calc ∑ v, d (Sum.inr j) (Sum.inl v) ≤ ∑ v, (d (Sum.inr j) (Sum.inr i) + d (Sum.inr i) (Sum.inl v)) :=
        Finset.sum_le_sum (fun v _ => hd.2.2.2 _ _ _)
    _ = _ := by
        rw [Finset.sum_add_distrib]; simp [mul_comm, add_comm]

/-- Lemmas 6.3/6.4/7.5 core: a RepApx Pruned Lottery costs at most `(1+2λ) SC(j)` for every
kept candidate `j`. -/
theorem pruned_bound [Nonempty V] (E : Election V C) (ε : ℝ) (k : ℕ) (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hfeas : ∀ p : ℝ, 0 < p → p ≤ 1 →
      θ * p ≤ lam * (1 - θ) ∨ θ * p ≤ lam * (1 - (1 / ((k : ℝ) + 1) + ε) * (p ^ k)⁻¹))
    (S : Finset C) (hS : IsQuasiKernel (majorityDigraph E θ) S) (q : S → ℝ)
    (hq : IsRepApxStableKLottery (E.restrict S) k ε q)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hc : IsConsistent E d)
    (j : C) (hj : j ∈ S) :
    expectedCost d (pushLottery S q) ≤ (1 + 2 * lam) * socialCost d j := by
  have hd' := restrictMetric_pseudo S d hd
  have hc' := restrictMetric_cons E S d hc
  set jj : S := ⟨j, hj⟩
  have hreg : ∀ a b : S, sPair (E.restrict S) a b ≤ θ := by
    intro a b
    by_cases hab : a = b
    · rw [hab, sPair_self]; exact hθ
    · rw [restrict_sPair E S a b hab]
      have := hS.1 a.1 a.2 b.1 b.2
      unfold majorityDigraph at this
      push Not at this
      exact (this (fun h => hab (Subtype.ext h))).le
  have key := master (E.restrict S) (restrictMetric S d) hd' hc' jj q hq.1 lam 0 0 0 0 hlam
    (by
      intro t ht
      have := regular_pointwise (E.restrict S) (xOf (restrictMetric S d) jj) jj (hd'.2.1 _) q
        hq.1 k (1 / ((k : ℝ) + 1) + ε) θ lam hlam hreg hq.2.2 hfeas t ht.le
      simp only [zero_mul, sub_zero, add_zero]; exact this)
  rw [restrict_expectedCost, restrict_socialCost] at key
  simp only [zero_mul, sub_zero, add_zero, max_self] at key
  linarith

/-- Lemma 7.4 (relaxed): under strong consistency some kept candidate has `SC ≤ (1+4α) SC(i)`. -/
theorem survivor_consistent [Nonempty V] (E : Election V C) (θ α : ℝ) (hα : 0 ≤ α)
    (S : Finset C) (hS : IsQuasiKernel (majorityDigraph E θ) S)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (i : C)
    (hcons : ∀ a b, θ ≤ sPair E a b → xOf d i a - xOf d i b ≤ α * (2 * socialCost d i)) :
    ∃ j ∈ S, socialCost d j ≤ (1 + 4 * α) * socialCost d i := by
  have hSC := socialCost_nonneg d hd i
  have hxi : xOf d i i = 0 := hd.2.1 _
  by_cases hiS : i ∈ S
  · exact ⟨i, hiS, by nlinarith⟩
  obtain ⟨u, huS, hu⟩ := hS.2 i hiS
  refine ⟨u, huS, ?_⟩
  have h1 := sc_le_add d hd i u
  rcases hu with ⟨_, hui⟩ | ⟨w, ⟨_, huw⟩, ⟨_, hwi⟩⟩
  · have := hcons u i hui
    rw [hxi] at this; nlinarith
  · have h2 := hcons u w huw
    have h3 := hcons w i hwi
    rw [hxi] at h3; nlinarith

lemma voterFrac_and_ge [Nonempty V] (P Q : V → Prop) :
    voterFrac V P + voterFrac V Q - 1 ≤ voterFrac V (fun v => P v ∧ Q v) := by
  have hn := card_pos_real (V := V)
  rw [voterFrac_eq_sum, voterFrac_eq_sum, voterFrac_eq_sum]
  have e : (1 : ℝ) = (∑ _v : V, (1 : ℝ)) / (Fintype.card V : ℝ) := by
    simp [hn.ne']
  rw [e, ← add_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq]

/-- Lemmas 4.6/4.7 combined with the quasi-kernel: some kept candidate has
`SC ≤ (4/θ - 3) SC(i)`, for `θ ∈ (0,1]`. -/
theorem survivor_general [Nonempty V] (E : Election V C) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (S : Finset C) (hS : IsQuasiKernel (majorityDigraph E θ) S)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hc : IsConsistent E d) (i : C) :
    ∃ j ∈ S, socialCost d j ≤ (4 / θ - 3) * socialCost d i := by
  have hSC := socialCost_nonneg d hd i
  have hK1 : 1 ≤ 4 / θ - 3 := by rw [le_sub_iff_add_le, le_div_iff₀ hθ0]; nlinarith
  by_cases hiS : i ∈ S
  · exact ⟨i, hiS, by nlinarith⟩
  obtain ⟨u, huS, hu⟩ := hS.2 i hiS
  refine ⟨u, huS, ?_⟩
  set lam := 2 * (1 - θ) / θ with hlamdef
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; apply div_nonneg <;> linarith
  have hlamθ : lam * θ = 2 * (1 - θ) := by rw [hlamdef]; field_simp
  have hK : 4 / θ - 3 = 1 + 2 * lam := by rw [hlamdef]; field_simp; ring
  rw [hK]
  -- general two-step estimate through `w`
  have gen : ∀ w : C, u ≠ w → θ ≤ sPair E u w →
      (w = i ∨ (w ≠ i ∧ θ ≤ sPair E w i)) →
      socialCost d u ≤ (1 + 2 * lam) * socialCost d i := by
    intro w huw h1 h2
    obtain ⟨g1, g2⟩ := two_step_metric E d hd hc i u w
    set xu := d (Sum.inr u) (Sum.inr i)
    set xw := d (Sum.inr w) (Sum.inr i)
    have hm0 : 0 ≤ min xu xw := le_min (hd.1 _ _) (hd.1 _ _)
    have hy0 : 0 ≤ max (xu - xw) 0 := le_max_right _ _
    set a := voterFrac V (fun v => E.prefers v u w ∧ E.prefers v w i)
    set t := voterFrac V (fun v => E.prefers v u w)
    set s := voterFrac V (fun v => E.prefers v w i)
    have ht : θ ≤ t := by rw [sPair_of_ne E huw] at h1; exact h1
    have ha0 : 0 ≤ a := voterFrac_nonneg _
    have hmterm : (1 - a) * min xu xw ≤ lam * s * min xu xw := by
      rcases h2 with h2 | ⟨hwi, h2⟩
      · have : min xu xw = 0 := by
          have : xw = 0 := by simp only [xw, h2]; exact hd.2.1 _
          rw [this]; exact le_antisymm (min_le_right _ _) (le_min (hd.1 _ _) le_rfl)
        rw [this]; simp
      · have hs : θ ≤ s := by rw [sPair_of_ne E hwi] at h2; exact h2
        have hand := voterFrac_and_ge (V := V) (fun v => E.prefers v u w)
          (fun v => E.prefers v w i)
        have : 1 - a ≤ lam * s := by nlinarith
        exact mul_le_mul_of_nonneg_right this hm0
    have hyterm : (1 - t) * max (xu - xw) 0 ≤ lam * t * max (xu - xw) 0 := by
      have : 1 - t ≤ lam * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this hy0
    have h3 := mul_le_mul_of_nonneg_left g2 hlam0
    linarith
  rcases hu with ⟨hui, hui'⟩ | ⟨w, ⟨huw, huw'⟩, ⟨hwi, hwi'⟩⟩
  · exact gen i hui hui' (Or.inl rfl)
  · exact gen w huw huw' (Or.inr ⟨hwi, hwi'⟩)

end restrict

section incons

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Lemma 7.3 (relaxed): if some pair with `s_{a≻b} ≥ 1/2 + β̃` has `x_a - x_b > 2α SC(i)`, an
`ε²`-RepApx Maximal Lottery has distortion at most `3 + 2(5+√17)ε - 2αβ̃`. -/
theorem repapx_ml_incons [Nonempty V] (E : Election V C) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D)
    (d : V ⊕ C → V ⊕ C → ℝ) (hd : IsPseudometric d) (hc : IsConsistent E d) (i : C)
    (α βt : ℝ) (hα : 0 ≤ α) (hβt : 0 ≤ βt) (a b : C) (hab : 1 / 2 + βt ≤ sPair E a b)
    (hx : α * (2 * socialCost d i) < xOf d i a - xOf d i b) :
    expectedCost d D ≤ (3 + 2 * (5 + Real.sqrt 17) * ε - 2 * α * βt) * socialCost d i := by
  obtain ⟨hL, ⟨DML, hML, hsupp⟩, hrep⟩ := hD
  set M := (5 + Real.sqrt 17) * socialCost d i
  set N := α * (2 * socialCost d i)
  have hSC := socialCost_nonneg d hd i
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hxi : xOf d i i = 0 := hd.2.1 _
  have htail : ∀ t, M ≤ t → ellX E (xOf d i) D t = 0 := by
    intro t htM
    apply ellX_tail
    intro j hj
    have hjpos : 0 < DML j := by
      rcases lt_or_eq_of_le (((isMaximalLottery_iff E DML).1 hML).1.1 j) with h | h
      · exact h
      · exact absurd h.symm (hsupp j hj)
    have h1 := (support_ml_distortion.2 E DML hML j hjpos d hd hc i)
    have h2 := xOf_le_sc d hd i j
    simp only [M] at htM
    linarith
  have hpt : ∀ t, 0 < t → ellX E (xOf d i) D t ≤
      1 * rrX E (xOf d i) t + (2 * ε) * stepFn M t - βt * stepFn N t := by
    intro t ht
    obtain ⟨h1, h2⟩ := ml_pointwise E (xOf d i) i hxi D hL ε hε0 hε1 hrep t ht.le
    have hrr0 : 0 ≤ rrX E (xOf d i) t := by unfold rrX; exact voterFrac_nonneg _
    by_cases htN : t < N
    · have hne : a ≠ b := by
        rintro rfl; simp only [sub_self] at hx; linarith
      have hrr : sPair E a b ≤ rrX E (xOf d i) t := by
        rw [sPair_of_ne E hne]
        exact voterFrac_mono (fun v h => ⟨a, b, h, by linarith⟩)
      by_cases htM : t < M
      · simp only [stepFn, if_pos htM, if_pos htN]; linarith
      · push Not at htM
        rw [htail t htM]
        simp only [stepFn, if_neg (not_lt.2 htM), if_pos htN]; linarith
    · by_cases htM : t < M
      · simp only [stepFn, if_pos htM, if_neg htN]; linarith
      · push Not at htM
        rw [htail t htM]
        simp only [stepFn, if_neg (not_lt.2 htM), if_neg htN]; linarith
  have key := master E d hd hc i D hL 1 (2 * ε) M βt N zero_le_one hpt
  rw [max_eq_left hM0, max_eq_left hN0] at key
  simp only [M, N] at key
  nlinarith

end incons

end BoundedRandDistortion


namespace BoundedRandDistortion

lemma feas_7_6 : ∀ p : ℝ, 0 < p → p ≤ 1 →
    (1 / 2 + 1 / 40 : ℝ) * p ≤ 87 / 100 * (1 - (1 / 2 + 1 / 40)) ∨
    (1 / 2 + 1 / 40 : ℝ) * p ≤
      87 / 100 * (1 - (1 / (((3 : ℕ) : ℝ) + 1) + 1 / 1000) * (p ^ 3)⁻¹) := by
  intro p hp0 hp1
  by_cases hp : p ≤ 157 / 200
  · left; nlinarith
  · right
    push Not at hp
    have hp3 : 0 < p ^ 3 := pow_pos hp0 3
    push_cast
    rw [mul_sub, mul_one, le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [show 87 / 100 * ((1 / ((3 : ℝ) + 1) + 1 / 1000) * (p ^ 3)⁻¹) =
      (87 / 100 * (1 / ((3 : ℝ) + 1) + 1 / 1000)) / p ^ 3 by field_simp]
    rw [div_le_iff₀ hp3]
    set s := p - 157 / 200 with hs
    have hs0 : 0 < s := by rw [hs]; linarith
    have hs1 : s ≤ 43 / 200 := by rw [hs]; linarith
    have hpe : p = 157 / 200 + s := by rw [hs]; ring
    rw [hpe]
    nlinarith [mul_pos hs0 hs0, mul_pos (mul_pos hs0 hs0) hs0,
      mul_pos (mul_pos (mul_pos hs0 hs0) hs0) hs0, mul_nonneg hs0.le (sub_nonneg.2 hs1)]

theorem mixing_main :
    ∃ μ βt ε₁ ε₂ : ℝ, μ ∈ Set.Ioo (0 : ℝ) 1 ∧ βt ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / 2 + βt ≤ 1 ∧
      ε₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, c < 3 ∧
        ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] (E : Election V C)
          (D₁ D₂ : C → ℝ), IsRepApxMaximalLottery E (ε₁ ^ 2) D₁ →
            IsRepApxPrunedLottery E ε₂ k (1 / 2 + βt) D₂ →
              LotteryDistortionAtMost E (fun j => μ * D₁ j + (1 - μ) * D₂ j) c := by
  refine ⟨1 - 1 / 40000, 1 / 40, 1 / 10 ^ 8, 1 / 1000, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, 3, by norm_num, 3 - 1 / 10 ^ 6, by norm_num, ?_⟩
  intro V C _ _ _ E D₁ D₂ h₁ h₂ d hd hc i
  obtain ⟨S, hS, q, hq, rfl⟩ := h₂
  have hSC := socialCost_nonneg d hd i
  have h17 : Real.sqrt 17 ≤ 9 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h17' : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have hexp : expectedCost d (fun j => (1 - 1 / 40000) * D₁ j + (1 - (1 - 1 / 40000)) *
      pushLottery S q j) = (1 - 1 / 40000) * expectedCost d D₁ +
      (1 - (1 - 1 / 40000)) * expectedCost d (pushLottery S q) := by
    unfold expectedCost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hexp]
  have hE2 : ∀ j ∈ S, expectedCost d (pushLottery S q) ≤
      (1 + 2 * (87 / 100)) * socialCost d j := fun j hj =>
    pruned_bound E (1 / 1000) 3 (1 / 2 + 1 / 40) (by norm_num) (87 / 100) (by norm_num)
      feas_7_6 S hS q hq d hd hc j hj
  have hε1 : (0 : ℝ) ≤ 1 / 10 ^ 8 := by norm_num
  have hε1' : (1 : ℝ) / 10 ^ 8 ≤ 1 := by norm_num
  by_cases hcons : ∀ a b, 1 / 2 + 1 / 40 ≤ sPair E a b →
      xOf d i a - xOf d i b ≤ 1 / 100 * (2 * socialCost d i)
  · obtain ⟨j, hj, hjb⟩ := survivor_consistent E (1 / 2 + 1 / 40) (1 / 100) (by norm_num) S hS
      d hd i hcons
    have e2 := hE2 j hj
    have e1 := repapx_ml_bound E (1 / 10 ^ 8) hε1 hε1' D₁ h₁ d hd hc i
    have e2' : expectedCost d (pushLottery S q) ≤
        (1 + 2 * (87 / 100)) * ((1 + 4 * (1 / 100)) * socialCost d i) :=
      le_trans e2 (mul_le_mul_of_nonneg_left hjb (by norm_num))
    have e1' : expectedCost d D₁ ≤ (3 + 28 * (1 / 10 ^ 8)) * socialCost d i := by
      refine le_trans e1 (mul_le_mul_of_nonneg_right ?_ hSC); nlinarith
    nlinarith
  · push Not at hcons
    obtain ⟨a, b, hab, hx⟩ := hcons
    have e1 := repapx_ml_incons E (1 / 10 ^ 8) hε1 hε1' D₁ h₁ d hd hc i (1 / 100) (1 / 40)
      (by norm_num) (by norm_num) a b hab hx
    obtain ⟨j, hj, hjb⟩ := survivor_general E (1 / 2 + 1 / 40) (by norm_num) (by norm_num) S hS
      d hd hc i
    have e2 := hE2 j hj
    have e2' : expectedCost d (pushLottery S q) ≤
        (1 + 2 * (87 / 100)) * ((4 / (1 / 2 + 1 / 40) - 3) * socialCost d i) :=
      le_trans e2 (mul_le_mul_of_nonneg_left hjb (by norm_num))
    have e1' : expectedCost d D₁ ≤
        (3 + 28 * (1 / 10 ^ 8) - 2 * (1 / 100) * (1 / 40)) * socialCost d i := by
      refine le_trans e1 (mul_le_mul_of_nonneg_right ?_ hSC); nlinarith
    nlinarith

end BoundedRandDistortion

open BoundedRandDistortion in
theorem solution :
    ∃ μ βt ε₁ ε₂ : ℝ, μ ∈ Set.Ioo (0 : ℝ) 1 ∧ βt ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 / 2 + βt ≤ 1 ∧
      ε₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ c : ℝ, c < 3 ∧
        ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] (E : Election V C)
          (D₁ D₂ : C → ℝ), IsRepApxMaximalLottery E (ε₁ ^ 2) D₁ →
            IsRepApxPrunedLottery E ε₂ k (1 / 2 + βt) D₂ →
              LotteryDistortionAtMost E (fun j => μ * D₁ j + (1 - μ) * D₂ j) c :=
  mixing_main
