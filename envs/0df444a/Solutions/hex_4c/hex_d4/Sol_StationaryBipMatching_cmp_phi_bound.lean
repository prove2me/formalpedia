-- Prove2me | solution 1 for StationaryBipMatching.cmp_phi_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:11.399211+00:00
-- url     : https://prove2.me/submissions/fc68c0f3-dad8-43bb-9042-ef69418df3d4

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot


open MeasureTheory Finset
open scoped Classical

namespace T4

lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have h2 : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ hpos]; linarith
  have h4 : x / (1 + x) = 1 - 1 / (1 + x) := by field_simp; ring
  linarith

lemma half_le_one_sub_exp_neg {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : y / 2 ≤ 1 - Real.exp (-y) := by
  have h := one_sub_exp_neg_ge hy
  have : y / 2 ≤ y / (1 + y) := div_le_div_of_nonneg_left hy (by linarith) (by linarith)
  linarith

lemma expChord_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ StationaryBipMatching.expChord M := by
  unfold StationaryBipMatching.expChord
  split_ifs with h
  · norm_num
  · have : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact div_nonneg (by linarith) hM

lemma expChord_ge_half {M : ℝ} (hM : 0 ≤ M) (hM1 : M ≤ 1) :
    1 / 2 ≤ StationaryBipMatching.expChord M := by
  unfold StationaryBipMatching.expChord
  split_ifs with h
  · norm_num
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm h)
    have h1 := one_sub_exp_neg_ge hM
    rw [le_div_iff₀ hMpos]
    have : M / 2 ≤ M / (1 + M) := div_le_div_of_nonneg_left hM (by linarith) (by linarith)
    linarith

lemma exp_121_le : Real.exp (121 / 100) ≤ 7 / 2 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : 79 / 100 ≤ Real.exp (-(21 / 100)) := by linarith [Real.add_one_le_exp (-(21 / 100 : ℝ))]
  have h3 : Real.exp (121 / 100) = Real.exp 1 * Real.exp (21 / 100) := by
    rw [← Real.exp_add]; norm_num
  have h4 : Real.exp (21 / 100) * Real.exp (-(21 / 100)) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos (21 / 100 : ℝ)
  have h5 : Real.exp (21 / 100) ≤ 100 / 79 := by nlinarith
  rw [h3]
  have h6 := Real.exp_pos 1
  nlinarith

lemma exp_neg_121_ge : 2 / 7 ≤ Real.exp (-(121 / 100)) := by
  rw [Real.exp_neg]
  have h := exp_121_le
  have hp := Real.exp_pos (121 / 100 : ℝ)
  rw [le_inv_comm₀ (by norm_num) hp]
  linarith

lemma exp_neg_one_ge : 1 / 3 ≤ Real.exp (-1) := by
  rw [Real.exp_neg]
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  rw [le_inv_comm₀ (by norm_num) hp]
  linarith

/-- The abstract form of `cmpQ`. -/
noncomputable def Qf {m k : ℕ} (E : Fin m → Fin k → Prop) (a ν : Fin m → ℝ) (j kk : Fin k)
    (v : ℝ) : ℝ :=
  1 - Real.exp (-(∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j), a l +
    ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j), a l * (1 - Real.exp (-(ν l * v)))))

lemma Qf_mono_arg {X y : ℝ} (h : y ≤ X) : 1 - Real.exp (-y) ≤ 1 - Real.exp (-X) := by
  have : Real.exp (-X) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma one_sub_exp_nonneg {X : ℝ} (h : 0 ≤ X) : 0 ≤ 1 - Real.exp (-X) := by
  have : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma Qf_nonneg {m k : ℕ} (E : Fin m → Fin k → Prop) (a ν : Fin m → ℝ) (j kk : Fin k) (v : ℝ)
    (ha : ∀ l, 0 ≤ a l) (hν : ∀ l, 0 ≤ ν l) (hv : 0 ≤ v) : 0 ≤ Qf E a ν j kk v := by
  unfold Qf
  apply one_sub_exp_nonneg
  apply add_nonneg
  · exact sum_nonneg fun l _ => ha l
  · exact sum_nonneg fun l _ => mul_nonneg (ha l) (one_sub_exp_nonneg (mul_nonneg (hν l) hv))

lemma Qf_le_one {m k : ℕ} (E : Fin m → Fin k → Prop) (a ν : Fin m → ℝ) (j kk : Fin k) (v : ℝ) :
    Qf E a ν j kk v ≤ 1 := by
  unfold Qf
  have := Real.exp_pos (-(∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j), a l +
    ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j), a l * (1 - Real.exp (-(ν l * v)))))
  linarith

/-- Swapping the double sum over online types in `J` and offline types in `S`. -/
lemma swap_sum {m k : ℕ} (E : Fin m → Fin k → Prop) (gam : Fin k → ℝ) (a : Fin m → ℝ)
    (J : Finset (Fin k)) (S : Finset (Fin m)) :
    ∑ kk ∈ J, gam kk * ∑ l ∈ S.filter (fun l => E l kk), a l =
      ∑ l ∈ S, a l * ∑ kk ∈ J.filter (fun kk => E l kk), gam kk := by
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro kk _
  split_ifs <;> ring

end T4


open MeasureTheory Finset
open scoped Classical

namespace T4

/-- The pointwise neighbour bound (Claim 3.17 core-set argument): for an offline type `i` whose
kept online neighbours all have load `≥ 0.499`, while `j` has load `≤ 0.55`,
`Σ_{k ∈ N_i} γ_k q_{j,k}(v) ≥ Γ_i (1 - e^{-Γ_i v/4}) / 42`. -/
lemma nbr_bound {m k : ℕ} (E : Fin m → Fin k → Prop) (gam : Fin k → ℝ) (a ν : Fin m → ℝ)
    (j : Fin k) (i : Fin m)
    (hgam : ∀ kk, 0 ≤ gam kk) (ha : ∀ l, 0 ≤ a l)
    (hν : ∀ l, (∑ kk ∈ univ.filter (fun kk => E l kk), gam kk) ≤ ν l)
    (hτ : ∀ kk, E i kk → 499 / 1000 ≤ ∑ l ∈ univ.filter (fun l => E l kk), a l)
    (hA : ∑ l ∈ univ.filter (fun l => E l j), a l ≤ 11 / 20) (v : ℝ) (hv : 0 ≤ v) :
    (1 / 42) * (∑ kk ∈ univ.filter (fun kk => E i kk), gam kk) *
        (1 - Real.exp (-((∑ kk ∈ univ.filter (fun kk => E i kk), gam kk) * v / 4))) ≤
      ∑ kk ∈ univ.filter (fun kk => E i kk), gam kk * Qf E a ν j kk v := by
  set Ni := univ.filter (fun kk => E i kk) with hNi
  set Nj := univ.filter (fun l => E l j) with hNj
  set G := ∑ kk ∈ Ni, gam kk with hG
  have hνnn : ∀ l, 0 ≤ ν l := fun l => le_trans (sum_nonneg fun kk _ => hgam kk) (hν l)
  have hQ0 : ∀ kk, 0 ≤ Qf E a ν j kk v := fun kk => Qf_nonneg E a ν j kk v ha hνnn hv
  set P : Fin k → Prop := fun kk => ∑ l ∈ univ.filter (fun l => E l kk ∧ ¬ E l j), a l < 1 / 20
    with hP
  set Jc := Ni.filter P with hJc
  set Gt := ∑ kk ∈ Jc, gam kk with hGt
  have hGt0 : 0 ≤ Gt := sum_nonneg fun kk _ => hgam kk
  have hGtG : Gt ≤ G := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun kk _ _ => hgam kk)
  have hsplit : ∑ kk ∈ Ni, gam kk * Qf E a ν j kk v =
      ∑ kk ∈ Jc, gam kk * Qf E a ν j kk v + ∑ kk ∈ Ni.filter (fun kk => ¬ P kk),
        gam kk * Qf E a ν j kk v := (sum_filter_add_sum_filter_not Ni P _).symm
  have hGsplit : G = Gt + ∑ kk ∈ Ni.filter (fun kk => ¬ P kk), gam kk :=
    (sum_filter_add_sum_filter_not Ni P _).symm
  -- independent neighbours
  have hind : (1 / 21) * (G - Gt) ≤ ∑ kk ∈ Ni.filter (fun kk => ¬ P kk),
      gam kk * Qf E a ν j kk v := by
    rw [show G - Gt = ∑ kk ∈ Ni.filter (fun kk => ¬ P kk), gam kk by linarith, mul_sum]
    apply sum_le_sum
    intro kk hkk
    have hnP : ¬ P kk := (mem_filter.mp hkk).2
    simp only [hP, not_lt] at hnP
    have hq : 1 / 21 ≤ Qf E a ν j kk v := by
      have h1 := one_sub_exp_neg_ge (show (0 : ℝ) ≤ 1 / 20 by norm_num)
      have h2 : (1 : ℝ) / 20 ≤ ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j), a l +
          ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j), a l * (1 - Real.exp (-(ν l * v))) := by
        have : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j),
            a l * (1 - Real.exp (-(ν l * v))) :=
          sum_nonneg fun l _ => mul_nonneg (ha l) (one_sub_exp_nonneg (mul_nonneg (hνnn l) hv))
        linarith
      have h3 := Qf_mono_arg h2
      norm_num at h1
      unfold Qf
      linarith
    nlinarith [hgam kk]
  -- correlated neighbours: the core set
  set w : Fin m → ℝ := fun l => ∑ kk ∈ Jc.filter (fun kk => E l kk), gam kk with hw
  set O := Nj.filter (fun l => Gt / 2 < w l) with hO
  set aO := ∑ l ∈ O, a l with haO
  have hwle : ∀ l, w l ≤ Gt := fun l =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun kk _ _ => hgam kk)
  have hwν : ∀ l, w l ≤ ν l := fun l => le_trans
    (sum_le_sum_of_subset_of_nonneg (fun kk hkk => by
      simp only [mem_filter, mem_univ, true_and] at hkk ⊢; exact hkk.2)
      (fun kk _ _ => hgam kk)) (hν l)
  have hsetj : ∀ kk, univ.filter (fun l => E l kk ∧ E l j) = Nj.filter (fun l => E l kk) := by
    intro kk; ext l; simp [hNj, and_comm]
  -- counting
  have hcount1 : (449 / 1000) * Gt ≤ ∑ kk ∈ Jc, gam kk * ∑ l ∈ Nj.filter (fun l => E l kk), a l := by
    rw [hGt, mul_sum]
    apply sum_le_sum
    intro kk hkk
    have hkP : P kk := (mem_filter.mp hkk).2
    have hki : E i kk := by
      have := (mem_filter.mp hkk).1; simpa [hNi] using this
    have h1 := hτ kk hki
    have h2 : ∑ l ∈ univ.filter (fun l => E l kk), a l =
        ∑ l ∈ univ.filter (fun l => E l kk ∧ E l j), a l +
          ∑ l ∈ univ.filter (fun l => E l kk ∧ ¬ E l j), a l := by
      rw [← sum_filter_add_sum_filter_not (univ.filter (fun l => E l kk)) (fun l => E l j)]
      simp only [filter_filter]
    rw [← hsetj kk]
    simp only [hP] at hkP
    nlinarith [hgam kk]
  have hcount2 : ∑ kk ∈ Jc, gam kk * ∑ l ∈ Nj.filter (fun l => E l kk), a l ≤
      (Gt / 2) * (∑ l ∈ Nj, a l) + (Gt / 2) * aO := by
    rw [swap_sum]
    have hpt : ∀ l ∈ Nj, a l * w l ≤ Gt / 2 * a l + (if Gt / 2 < w l then Gt / 2 * a l else 0) := by
      intro l _
      split_ifs with h
      · nlinarith [ha l, hwle l]
      · push Not at h; nlinarith [ha l]
    calc ∑ l ∈ Nj, a l * w l
        ≤ ∑ l ∈ Nj, (Gt / 2 * a l + (if Gt / 2 < w l then Gt / 2 * a l else 0)) := sum_le_sum hpt
      _ = (Gt / 2) * (∑ l ∈ Nj, a l) + (Gt / 2) * aO := by
        rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum]
  have haO3 : Gt / 3 ≤ Gt * aO := by
    have : (Gt / 2) * (∑ l ∈ Nj, a l) ≤ (Gt / 2) * (11 / 20) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    nlinarith
  set φ := 1 - Real.exp (-(Gt * v / 2)) with hφ
  have hφ0 : 0 ≤ φ := one_sub_exp_nonneg (by positivity)
  have hφ1 : φ ≤ 1 := by have := Real.exp_pos (-(Gt * v / 2)); linarith
  have hOsub : O ⊆ Nj := filter_subset _ _
  have hcorq : ∀ kk ∈ Jc, (1 / 2) * φ * ∑ l ∈ O.filter (fun l => E l kk), a l ≤
      Qf E a ν j kk v := by
    intro kk _
    set S := ∑ l ∈ O.filter (fun l => E l kk), a l with hS
    have hS0 : 0 ≤ S := sum_nonneg fun l _ => ha l
    have hS1 : S ≤ 11 / 20 := le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_trans (filter_subset _ _) hOsub)
        (fun l _ _ => ha l)) hA
    have hy0 : 0 ≤ φ * S := mul_nonneg hφ0 hS0
    have hy1 : φ * S ≤ 1 := by nlinarith
    have hX : φ * S ≤ ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j), a l +
        ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j), a l * (1 - Real.exp (-(ν l * v))) := by
      have h1 : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ ¬ E l j), a l :=
        sum_nonneg fun l _ => ha l
      have h2 : φ * S ≤ ∑ l ∈ O.filter (fun l => E l kk), a l * (1 - Real.exp (-(ν l * v))) := by
        rw [hS, mul_sum]
        apply sum_le_sum
        intro l hl
        have hlO : l ∈ O := (mem_filter.mp hl).1
        have hwl : Gt / 2 < w l := (mem_filter.mp hlO).2
        have hνl : Gt / 2 ≤ ν l := le_trans hwl.le (hwν l)
        have : φ ≤ 1 - Real.exp (-(ν l * v)) := by
          apply Qf_mono_arg
          nlinarith
        nlinarith [ha l]
      have h3 : ∑ l ∈ O.filter (fun l => E l kk), a l * (1 - Real.exp (-(ν l * v))) ≤
          ∑ l ∈ Finset.univ.filter (fun l => E l kk ∧ E l j), a l * (1 - Real.exp (-(ν l * v))) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro l hl
          have hlO : l ∈ O := (mem_filter.mp hl).1
          have hlj : l ∈ Nj := hOsub hlO
          simp only [hNj, mem_filter, mem_univ, true_and] at hl hlj ⊢
          exact ⟨hl.2, hlj⟩
        · intro l _ _
          exact mul_nonneg (ha l) (one_sub_exp_nonneg (mul_nonneg (hνnn l) hv))
      linarith
    have h4 := half_le_one_sub_exp_neg hy0 hy1
    have h5 := Qf_mono_arg hX
    unfold Qf
    linarith
  have hcor : φ * Gt / 12 ≤ ∑ kk ∈ Jc, gam kk * Qf E a ν j kk v := by
    have h1 : ∑ kk ∈ Jc, gam kk * ((1 / 2) * φ * ∑ l ∈ O.filter (fun l => E l kk), a l) ≤
        ∑ kk ∈ Jc, gam kk * Qf E a ν j kk v :=
      sum_le_sum fun kk hkk => mul_le_mul_of_nonneg_left (hcorq kk hkk) (hgam kk)
    have h2 : ∑ kk ∈ Jc, gam kk * ((1 / 2) * φ * ∑ l ∈ O.filter (fun l => E l kk), a l) =
        (1 / 2) * φ * ∑ l ∈ O, a l * w l := by
      rw [← swap_sum, mul_sum]
      apply sum_congr rfl; intro kk _; ring
    have h3 : (Gt / 2) * aO ≤ ∑ l ∈ O, a l * w l := by
      rw [haO, mul_sum]
      apply sum_le_sum
      intro l hl
      have hwl : Gt / 2 < w l := (mem_filter.mp hl).2
      nlinarith [ha l]
    have h4 : φ * Gt / 12 ≤ (1 / 2) * φ * ((Gt / 2) * aO) := by nlinarith
    have h5 : (1 / 2) * φ * ((Gt / 2) * aO) ≤ (1 / 2) * φ * ∑ l ∈ O, a l * w l :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  -- combine
  set ψ := 1 - Real.exp (-(G * v / 4)) with hψ
  have hG0 : 0 ≤ G := le_trans hGt0 hGtG
  have hψ0 : 0 ≤ ψ := one_sub_exp_nonneg (by positivity)
  have hψ1 : ψ ≤ 1 := by have := Real.exp_pos (-(G * v / 4)); linarith
  rw [hsplit]
  have hind0 := hind
  by_cases hc : G / 2 ≤ Gt
  · have hφψ : ψ ≤ φ := Qf_mono_arg (by nlinarith)
    have e1 : G * ψ ≤ (2 * Gt) * φ := mul_le_mul (by linarith) hφψ hψ0 (by linarith)
    have e2 : 0 ≤ (1 / 21) * (G - Gt) := by linarith
    have e3 : 0 ≤ Gt * φ := mul_nonneg hGt0 hφ0
    linarith
  · have e1 : G * ψ ≤ G := mul_le_of_le_one_right hG0 hψ1
    have e2 : 0 ≤ φ * Gt := mul_nonneg hφ0 hGt0
    linarith

end T4


open MeasureTheory Finset
open scoped Classical

namespace T4

open StationaryBipMatching

lemma Qf_continuous {m k : ℕ} (E : Fin m → Fin k → Prop) (a ν : Fin m → ℝ) (j kk : Fin k) :
    Continuous (Qf E a ν j kk) := by
  unfold Qf
  fun_prop

/-- Integrating the pointwise neighbour bound against `e^{-ν v}`. -/
lemma int_lower {k : ℕ} (ν G : ℝ) (hν : 0 < ν) (hG : ν ≤ 11 * G) (S : Finset (Fin k))
    (gam : Fin k → ℝ) (Q : Fin k → ℝ → ℝ) (hQc : ∀ kk, Continuous (Q kk))
    (hQ0 : ∀ kk v, 0 ≤ v → 0 ≤ Q kk v) (hQ1 : ∀ kk v, Q kk v ≤ 1)
    (hpt : ∀ v, 0 ≤ v → (1 / 42) * G * (1 - Real.exp (-(G * v / 4))) ≤
      ∑ kk ∈ S, gam kk * Q kk v) :
    1 / 25410 ≤ ∑ kk ∈ S, gam kk * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(ν * v)) * Q kk v := by
  have hGpos : 0 < G := by linarith
  have hexpI : ∀ c : ℝ, 0 < c → IntegrableOn (fun v : ℝ => Real.exp (-(c * v))) (Set.Ioi 0) := by
    intro c hc
    have := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    simpa [neg_mul] using this
  have hexpV : ∀ c : ℝ, 0 < c → ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(c * v)) = 1 / c := by
    intro c hc
    have := integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at this
    rw [this]; field_simp
  have hint : ∀ kk, IntegrableOn (fun v => Real.exp (-(ν * v)) * Q kk v) (Set.Ioi 0) := by
    intro kk
    refine Integrable.mono' (hexpI ν hν) ?_ ?_
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
        (hQc kk)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : (0 : ℝ) ≤ v := le_of_lt hv
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hQ0 kk v hv0))]
      have := hQ1 kk v
      have hp := Real.exp_pos (-(ν * v))
      nlinarith [hQ0 kk v hv0]
  have hswap : ∑ kk ∈ S, gam kk * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(ν * v)) * Q kk v =
      ∫ v in Set.Ioi (0 : ℝ), ∑ kk ∈ S, gam kk * (Real.exp (-(ν * v)) * Q kk v) := by
    rw [integral_finsetSum S (fun kk _ => (hint kk).const_mul (gam kk))]
    apply sum_congr rfl
    intro kk _
    rw [integral_const_mul]
  rw [hswap]
  set c := (1 / 42) * G with hc
  have hlhsI : IntegrableOn (fun v => c * (Real.exp (-(ν * v)) - Real.exp (-((ν + G / 4) * v))))
      (Set.Ioi 0) :=
    ((hexpI ν hν).sub (hexpI (ν + G / 4) (by linarith))).const_mul c
  have hlhsV : ∫ v in Set.Ioi (0 : ℝ), c * (Real.exp (-(ν * v)) - Real.exp (-((ν + G / 4) * v))) =
      c * (1 / ν - 1 / (ν + G / 4)) := by
    rw [integral_const_mul, integral_sub (hexpI ν hν) (hexpI (ν + G / 4) (by linarith)),
      hexpV ν hν, hexpV (ν + G / 4) (by linarith)]
  have hmono : ∫ v in Set.Ioi (0 : ℝ), c * (Real.exp (-(ν * v)) - Real.exp (-((ν + G / 4) * v))) ≤
      ∫ v in Set.Ioi (0 : ℝ), ∑ kk ∈ S, gam kk * (Real.exp (-(ν * v)) * Q kk v) := by
    apply setIntegral_mono_on hlhsI
      (integrable_finsetSum S (fun kk _ => (hint kk).const_mul (gam kk))) measurableSet_Ioi
    intro v hv
    have hv0 : (0 : ℝ) ≤ v := le_of_lt hv
    have h1 : c * (Real.exp (-(ν * v)) - Real.exp (-((ν + G / 4) * v))) =
        Real.exp (-(ν * v)) * (c * (1 - Real.exp (-(G * v / 4)))) := by
      have : Real.exp (-((ν + G / 4) * v)) = Real.exp (-(ν * v)) * Real.exp (-(G * v / 4)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]; ring
    have h2 : ∑ kk ∈ S, gam kk * (Real.exp (-(ν * v)) * Q kk v) =
        Real.exp (-(ν * v)) * ∑ kk ∈ S, gam kk * Q kk v := by
      rw [mul_sum]; apply sum_congr rfl; intro kk _; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (hpt v hv0) (Real.exp_pos _).le
  have hval : 1 / 25410 ≤ c * (1 / ν - 1 / (ν + G / 4)) := by
    have e1 : 1 / ν - 1 / (ν + G / 4) = G / (ν * (4 * ν + G)) := by
      field_simp; ring
    rw [e1, hc]
    have hd : 0 < ν * (4 * ν + G) := by positivity
    have e2 : (1 / 42) * G * (G / (ν * (4 * ν + G))) = G ^ 2 / (42 * (ν * (4 * ν + G))) := by
      field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

end T4


open MeasureTheory Finset
open scoped Classical

namespace T4

open StationaryBipMatching

lemma gamma_nonneg {m k : ℕ} (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (hgam : ∀ j, 0 < gam j) (i : Fin m) : 0 ≤ cmpGamma gam E i := by
  unfold cmpGamma; exact sum_nonneg fun j _ => (hgam j).le

lemma nu_pos {m k : ℕ} (mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (i : Fin m) : 0 < cmpNu mu gam E i := by
  unfold cmpNu; linarith [hmu i, gamma_nonneg gam E hgam i]

/-- (D1): `(1-ε') x_{i,a}/μ_i ≤ λ_i/ν_i`. -/
lemma d1 {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ)
    (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (hε : 0 < ε') (hε1 : ε' < 1)
    (hxa : ∀ i, 0 ≤ xa i)
    (h1 : ∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i)
    (h3 : ∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i)
    (i : Fin m) : (1 - ε') * (xa i / mu i) ≤ lam i / cmpNu mu gam E i := by
  set t := xa i / mu i with ht
  have ht0 : 0 ≤ t := div_nonneg (hxa i) (hmu i).le
  have hsum : (1 - ε') * t * cmpGamma gam E i ≤ ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j := by
    unfold cmpGamma
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hE : E i j := by simpa using hj
    have := (h3 i j hE).1
    rw [le_div_iff₀ (hgam j)] at this
    linarith
  have hxa_eq : xa i = t * mu i := by rw [ht, div_mul_cancel₀ _ (hmu i).ne']
  rw [le_div_iff₀ (nu_pos mu gam E hmu hgam i)]
  unfold cmpNu
  have := h1 i
  have h4 : (1 - ε') * t * mu i ≤ t * mu i := by
    have := mul_nonneg hε.le (mul_nonneg ht0 (hmu i).le)
    nlinarith
  nlinarith

/-- (D2): every online type with a kept edge has load `≥ (1-ε')(1-2ε')`. -/
lemma d2 {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ)
    (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (hε : 0 < ε') (hε1 : ε' < 1)
    (hxa : ∀ i, 0 ≤ xa i)
    (h1 : ∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i)
    (h3 : ∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i)
    (h4 : ∀ j, (∃ i, E i j) →
      1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j)
    (j : Fin k) (hj : ∃ i, E i j) :
    (1 - ε') * (1 - 2 * ε') ≤ cmpLoad lam mu gam E j := by
  unfold cmpLoad
  have hs : (1 - ε') * ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j ≤
      ∑ i ∈ Finset.univ.filter (fun i => E i j), lam i / cmpNu mu gam E i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hE : E i j := by simpa using hi
    have e1 := (h3 i j hE).2
    have e2 := d1 lam mu gam E x xa ε' hmu hgam hε hε1 hxa h1 h3 i
    have : (1 - ε') * (x i j / gam j) ≤ (1 - ε') * (xa i / mu i) :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  have := h4 j hj
  have : (1 - ε') * (1 - 2 * ε') ≤
      (1 - ε') * ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j :=
    mul_le_mul_of_nonneg_left this (by linarith)
  linarith

/-- Robust Claim 3.17: the types with `Γ_i ≥ μ_i/10` carry load `≥ 1/4`. -/
lemma claim317 {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
    (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ)
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (hε : 0 < ε')
    (hε1 : ε' ≤ 1 / 10 ^ 7) (hx : ∀ i j, 0 ≤ x i j)
    (hxa : ∀ i, 0 ≤ xa i)
    (h1 : ∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i)
    (h2 : ∀ j (H : Finset (Fin m)), ∑ i ∈ H.filter (fun i => E i j), x i j ≤
        gam j * (1 - Real.exp (-(∑ i ∈ H, lam i / mu i))))
    (h3 : ∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i)
    (h4 : ∀ j, (∃ i, E i j) →
      1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j)
    (j : Fin k) (hj : ∃ i, E i j) (hA : cmpLoad lam mu gam E j < 11 / 10) :
    1 / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j ∧ mu i / 10 ≤ cmpGamma gam E i),
      lam i / cmpNu mu gam E i := by
  have hε1' : ε' < 1 := by linarith [show (1 : ℝ) / 10 ^ 7 < 1 by norm_num]
  set Nj := Finset.univ.filter (fun i => E i j) with hNj
  set H := Finset.univ.filter (fun i => E i j ∧ ¬ mu i / 10 ≤ cmpGamma gam E i) with hH
  set I := Finset.univ.filter (fun i => E i j ∧ mu i / 10 ≤ cmpGamma gam E i) with hI
  have hNsplit : ∀ f : Fin m → ℝ, ∑ i ∈ Nj, f i = ∑ i ∈ I, f i + ∑ i ∈ H, f i := by
    intro f
    rw [← sum_filter_add_sum_filter_not Nj (fun i => mu i / 10 ≤ cmpGamma gam E i)]
    simp only [hNj, hH, hI, filter_filter]
  -- loads on H
  have hHmu : ∀ i ∈ H, lam i / mu i ≤ 11 / 10 * (lam i / cmpNu mu gam E i) := by
    intro i hi
    have hlt : cmpGamma gam E i < mu i / 10 := by
      simp only [hH, mem_filter, mem_univ, true_and, not_le] at hi; exact hi.2
    have hν := nu_pos mu gam E hmu hgam i
    have e1 : lam i / mu i = (lam i / cmpNu mu gam E i) * (cmpNu mu gam E i / mu i) := by
      field_simp
    have e2 : cmpNu mu gam E i / mu i ≤ 11 / 10 := by
      rw [div_le_iff₀ (hmu i)]; unfold cmpNu; linarith
    rw [e1]
    have : 0 ≤ lam i / cmpNu mu gam E i := div_nonneg (hlam i).le hν.le
    nlinarith
  have hHA : ∑ i ∈ H, lam i / cmpNu mu gam E i ≤ cmpLoad lam mu gam E j := by
    have := hNsplit (fun i => lam i / cmpNu mu gam E i)
    have hI0 : 0 ≤ ∑ i ∈ I, lam i / cmpNu mu gam E i :=
      sum_nonneg fun i _ => div_nonneg (hlam i).le (nu_pos mu gam E hmu hgam i).le
    unfold cmpLoad
    linarith
  have hHmu' : ∑ i ∈ H, lam i / mu i ≤ 121 / 100 := by
    have := sum_le_sum hHmu
    rw [← mul_sum] at this
    linarith
  have hexp : 2 / 7 ≤ Real.exp (-(∑ i ∈ H, lam i / mu i)) :=
    le_trans exp_neg_121_ge (Real.exp_le_exp.mpr (by linarith))
  have hHx : ∑ i ∈ H, x i j / gam j ≤ 5 / 7 := by
    have e1 := h2 j H
    have e2 : H.filter (fun i => E i j) = H := by
      ext i; simp only [hH, mem_filter, mem_univ, true_and]; tauto
    rw [e2] at e1
    rw [← sum_div, div_le_iff₀ (hgam j)]
    nlinarith [hgam j]
  have hIx : (1 - ε') * ∑ i ∈ I, x i j / gam j ≤ ∑ i ∈ I, lam i / cmpNu mu gam E i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hE : E i j := by simp only [hI, mem_filter, mem_univ, true_and] at hi; exact hi.1
    have e1 := (h3 i j hE).2
    have e2 := d1 lam mu gam E x xa ε' hmu hgam hε hε1' hxa h1 h3 i
    have : (1 - ε') * (x i j / gam j) ≤ (1 - ε') * (xa i / mu i) :=
      mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  have hsat := h4 j hj
  rw [← hNj, hNsplit (fun i => x i j / gam j)] at hsat
  have : (1 - ε') * (2 / 7 - 2 * ε') ≤ (1 - ε') * ∑ i ∈ I, x i j / gam j :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

end T4


open MeasureTheory Finset
open scoped Classical

open StationaryBipMatching

theorem solution : ∃ ζ₀ δ : ℝ, 0 < ζ₀ ∧ 0 < δ ∧
    ∀ (m k : ℕ) (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop)
      (x : Fin m → Fin k → ℝ) (xa : Fin m → ℝ) (ε' : ℝ),
      (∀ i, 0 < lam i) → (∀ i, 0 < mu i) → (∀ j, 0 < gam j) →
      0 < ε' → ε' < δ →
      (∀ i j, 0 ≤ x i j) → (∀ i, 0 ≤ xa i) →
      (∀ i, xa i + ∑ j ∈ Finset.univ.filter (fun j => E i j), x i j ≤ lam i) →
      (∀ j (H : Finset (Fin m)), ∑ i ∈ H.filter (fun i => E i j), x i j ≤
        gam j * (1 - Real.exp (-(∑ i ∈ H, lam i / mu i)))) →
      (∀ i j, E i j → (1 - ε') * (xa i / mu i) ≤ x i j / gam j ∧ x i j / gam j ≤ xa i / mu i) →
      (∀ j, (∃ i, E i j) →
        1 - 2 * ε' ≤ ∑ i ∈ Finset.univ.filter (fun i => E i j), x i j / gam j) →
      ∀ j, (∃ i, E i j) → cmpPhi lam mu gam E j ≤ 1 / Real.exp 1 - ζ₀ := by
  refine ⟨1 / 10 ^ 7, 1 / 10 ^ 7, by norm_num, by norm_num, ?_⟩
  intro m k lam mu gam E x xa ε' hlam hmu hgam hε hεδ hx hxa h1 h2 h3 h4 j hj
  have hε1 : ε' ≤ 1 / 10 ^ 7 := hεδ.le
  have hε1' : ε' < 1 := by linarith [show (1 : ℝ) / 10 ^ 7 < 1 by norm_num]
  have hνpos := T4.nu_pos mu gam E hmu hgam
  have ha0 : ∀ i, 0 ≤ cmpHalfLoad lam mu gam E i := fun i =>
    div_nonneg (hlam i).le (by linarith [hνpos i])
  have hAlo := T4.d2 lam mu gam E x xa ε' hmu hgam hε hε1' hxa h1 h3 h4 j hj
  set A := cmpLoad lam mu gam E j with hAdef
  have hA0 : 0 ≤ A := by nlinarith
  have hQeq : ∀ kk v, cmpQ lam mu gam E j kk v =
      T4.Qf E (cmpHalfLoad lam mu gam E) (cmpNu mu gam E) j kk v := fun _ _ => rfl
  -- the inner integral terms
  set T : Fin m → ℝ := fun i => ∑ kk ∈ Finset.univ.filter (fun kk => E i kk), gam kk *
      ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(cmpNu mu gam E i * v)) * cmpQ lam mu gam E j kk v
    with hT
  have hT0 : ∀ i, 0 ≤ T i := by
    intro i
    apply sum_nonneg
    intro kk _
    apply mul_nonneg (hgam kk).le
    apply setIntegral_nonneg measurableSet_Ioi
    intro v hv
    rw [hQeq]
    exact mul_nonneg (Real.exp_pos _).le (T4.Qf_nonneg E _ _ j kk v ha0 (fun l => (hνpos l).le)
      (le_of_lt hv))
  have hYeq : cmpGainY lam mu gam E j =
      ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i * T i := rfl
  have hY0 : 0 ≤ cmpGainY lam mu gam E j := by
    rw [hYeq]; exact sum_nonneg fun i _ => mul_nonneg (ha0 i) (hT0 i)
  have hc0 : 0 ≤ expChord (A / 2) := T4.expChord_nonneg (by linarith)
  have hinv : 1 / Real.exp 1 = Real.exp (-1) := by rw [Real.exp_neg, one_div]
  have ht13 := T4.exp_neg_one_ge
  unfold cmpPhi
  rw [← hAdef, hinv]
  by_cases hcase : 11 / 10 ≤ A
  · have e1 : Real.exp (-A) * (1 - expChord (A / 2) * cmpGainY lam mu gam E j) ≤ Real.exp (-A) :=
      mul_le_of_le_one_right (Real.exp_pos _).le (by nlinarith)
    have e2 : Real.exp (-A) ≤ Real.exp (-(11 / 10)) := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp (-(11 / 10)) = Real.exp (-1) * Real.exp (-(1 / 10)) := by
      rw [← Real.exp_add]; norm_num
    have e4 : Real.exp (-(1 / 10)) ≤ 10 / 11 := by
      have := T4.one_sub_exp_neg_ge (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      norm_num at this ⊢; linarith
    have e5 : Real.exp (-1) * Real.exp (-(1 / 10)) ≤ Real.exp (-1) * (10 / 11) :=
      mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le
    norm_num at e5 ⊢
    linarith
  · push Not at hcase
    have hI := T4.claim317 lam mu gam E x xa ε' hlam hmu hgam hε hε1 hx hxa h1 h2 h3 h4 j hj hcase
    set I := Finset.univ.filter (fun i => E i j ∧ mu i / 10 ≤ cmpGamma gam E i) with hIdef
    -- loads of all neighbours
    have hhalf : ∀ kk, ∑ l ∈ Finset.univ.filter (fun l => E l kk), cmpHalfLoad lam mu gam E l =
        cmpLoad lam mu gam E kk / 2 := by
      intro kk
      unfold cmpLoad cmpHalfLoad
      rw [sum_div]
      apply sum_congr rfl
      intro l _
      rw [div_div, mul_comm]
    have hτ : ∀ i kk, E i kk → 499 / 1000 ≤
        ∑ l ∈ Finset.univ.filter (fun l => E l kk), cmpHalfLoad lam mu gam E l := by
      intro i kk hik
      rw [hhalf]
      have := T4.d2 lam mu gam E x xa ε' hmu hgam hε hε1' hxa h1 h3 h4 kk ⟨i, hik⟩
      nlinarith
    have hAj : ∑ l ∈ Finset.univ.filter (fun l => E l j), cmpHalfLoad lam mu gam E l ≤ 11 / 20 := by
      rw [hhalf, ← hAdef]; linarith
    have hνge : ∀ l, (∑ kk ∈ Finset.univ.filter (fun kk => E l kk), gam kk) ≤ cmpNu mu gam E l := by
      intro l; unfold cmpNu cmpGamma; linarith [hmu l]
    have hTI : ∀ i ∈ I, 1 / 25410 ≤ T i := by
      intro i hi
      have hG : mu i / 10 ≤ cmpGamma gam E i := by
        simp only [hIdef, mem_filter, mem_univ, true_and] at hi; exact hi.2
      apply T4.int_lower (cmpNu mu gam E i) (cmpGamma gam E i) (hνpos i)
        (by unfold cmpNu; linarith)
        _ gam (fun kk v => cmpQ lam mu gam E j kk v)
        (fun kk => T4.Qf_continuous E _ _ j kk)
        (fun kk v hv => T4.Qf_nonneg E _ _ j kk v ha0 (fun l => (hνpos l).le) hv)
        (fun kk v => T4.Qf_le_one E _ _ j kk v)
      intro v hv
      exact T4.nbr_bound E gam (cmpHalfLoad lam mu gam E) (cmpNu mu gam E) j i
        (fun kk => (hgam kk).le) ha0 hνge (hτ i) hAj v hv
    have hIsub : I ⊆ Finset.univ.filter (fun i => E i j) := by
      intro i hi; simp only [hIdef, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
    have hY : 1 / 203280 ≤ cmpGainY lam mu gam E j := by
      rw [hYeq]
      have e1 : ∑ i ∈ I, cmpHalfLoad lam mu gam E i * T i ≤
          ∑ i ∈ Finset.univ.filter (fun i => E i j), cmpHalfLoad lam mu gam E i * T i :=
        sum_le_sum_of_subset_of_nonneg hIsub (fun i _ _ => mul_nonneg (ha0 i) (hT0 i))
      have e2 : ∑ i ∈ I, cmpHalfLoad lam mu gam E i * (1 / 25410) ≤
          ∑ i ∈ I, cmpHalfLoad lam mu gam E i * T i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hTI i hi) (ha0 i)
      have e3 : ∑ i ∈ I, cmpHalfLoad lam mu gam E i * (1 / 25410) =
          (1 / 50820) * ∑ i ∈ I, lam i / cmpNu mu gam E i := by
        rw [mul_sum]; apply sum_congr rfl; intro i _
        unfold cmpHalfLoad; field_simp; ring
      linarith
    have hc : 1 / 2 ≤ expChord (A / 2) := T4.expChord_ge_half (by linarith) (by linarith)
    have hcY : 1 / 406560 ≤ expChord (A / 2) * cmpGainY lam mu gam E j := by
      have := mul_le_mul hc hY (by norm_num) hc0
      linarith
    set u := Real.exp (-A) with hu
    set t := Real.exp (-1) with ht
    have hu0 : 0 < u := Real.exp_pos _
    have e1 : u * (1 - expChord (A / 2) * cmpGainY lam mu gam E j) ≤ u * (1 - 1 / 406560) :=
      mul_le_mul_of_nonneg_left (by linarith) hu0.le
    -- u (1 - 3ε') ≤ t
    have hA3 : 1 - 3 * ε' ≤ A := by nlinarith
    have e2 : u * (1 - 3 * ε') ≤ t := by
      have f1 : u ≤ Real.exp (-1) * Real.exp (3 * ε') := by
        rw [hu, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have f2 : 1 - 3 * ε' ≤ Real.exp (-(3 * ε')) := by
        linarith [Real.add_one_le_exp (-(3 * ε'))]
      have f3 : Real.exp (3 * ε') * Real.exp (-(3 * ε')) = 1 := by
        rw [← Real.exp_add]; simp
      have f4 : 0 ≤ 1 - 3 * ε' := by linarith
      calc u * (1 - 3 * ε') ≤ Real.exp (-1) * Real.exp (3 * ε') * (1 - 3 * ε') :=
            mul_le_mul_of_nonneg_right f1 f4
        _ ≤ Real.exp (-1) * Real.exp (3 * ε') * Real.exp (-(3 * ε')) :=
            mul_le_mul_of_nonneg_left f2 (by positivity)
        _ = t := by rw [mul_assoc, f3, mul_one]
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have k1 : u * (1 - 1 / 406560) * (1 - 3 * ε') ≤ t * (1 - 1 / 406560) := by
      nlinarith
    have k2 : t * (1 - 1 / 406560) ≤ (t - 1 / 10 ^ 7) * (1 - 3 * ε') := by
      have : 0 ≤ t * ε' := mul_nonneg (by linarith) hε.le
      nlinarith
    have k3 : u * (1 - 1 / 406560) ≤ t - 1 / 10 ^ 7 :=
      le_of_mul_le_mul_right (k1.trans k2) (by linarith)
    linarith
