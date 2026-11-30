-- Prove2me | solution 1 for BddExp3SUM.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:26:14.909466+00:00
-- url     : https://prove2.me/submissions/8943015f-afc6-43a4-9f85-6f2f178efec5

import Mathlib
import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks
import Theorems.hex_1f.hex_93.Thm_BddExp3SUM_lemma_3

namespace Sol_BX_lemma_5
open BddExp3SUM
open Classical

variable {M r : ℕ} {T : Type*} [AddCommGroup T]

lemma card_filter_prod3 {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (P : α × β × γ → Prop) [DecidablePred P] :
    ((s ×ˢ t ×ˢ u).filter P).card = ∑ a ∈ s, ∑ b ∈ t, (u.filter fun c => P (a, b, c)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

lemma blocks_label_card (φ : Grp M r →+ T) {U : Finset (Grp M r)} {σ : ℕ}
    {parts : Finset (Finset (Grp M r))}
    (hb : IsBlockCut φ U σ parts) (z : Finset (Grp M r) → Grp M r)
    (hz : ∀ b ∈ parts, z b ∈ b) (c : T) :
    (parts.filter fun b => φ (z b) = c).card =
      ⌈((U.filter fun x => φ x = c).card : ℝ) / σ⌉₊ := by
  rw [← hb.count c]
  congr 1
  apply Finset.filter_congr
  intro b hb'
  constructor
  · intro h x hx
    rw [← h]
    exact hb.same_label b hb' x hx (z b) (hz b hb')
  · intro h
    exact h _ (hz b hb')

lemma probes_le (φ : Grp M r →+ T) (U₀ U₁ U₂ : Finset (Grp M r)) {σ : ℕ}
    {parts₂ parts₃ : Finset (Finset (Grp M r))}
    (hb₂ : IsBlockCut φ U₁ σ parts₂) (hb₃ : IsBlockCut φ U₂ σ parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b)
    (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    (probes φ U₀ parts₂ parts₃ z).card ≤ ∑ x ∈ U₀, ∑ c ∈ U₁.image φ,
      ⌈((U₁.filter fun y => φ y = c).card : ℝ) / σ⌉₊ *
        ⌈((U₂.filter fun y => φ y = -(φ x + c)).card : ℝ) / σ⌉₊ := by
  unfold probes
  rw [card_filter_prod3]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ∀ b₂ ∈ parts₂,
      (parts₃.filter fun b₃ => φ (x, b₂, b₃).1 + φ (z (x, b₂, b₃).2.1) +
        φ (z (x, b₂, b₃).2.2) = 0).card =
      ⌈((U₂.filter fun y => φ y = -(φ x + φ (z b₂))).card : ℝ) / σ⌉₊ := by
    intro b₂ _
    rw [← blocks_label_card φ hb₃ z hz₃]
    congr 1
    apply Finset.filter_congr
    intro b₃ _
    simp only
    rw [eq_neg_iff_add_eq_zero, add_comm]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comp (fun c => ⌈((U₂.filter fun y => φ y = -(φ x + c)).card : ℝ) / σ⌉₊)
    (fun b => φ (z b))]
  have hsub : parts₂.image (fun b => φ (z b)) ⊆ U₁.image φ := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (hb₂.subset b hb (hz₂ b hb))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul, blocks_label_card φ hb₂ z hz₂]

lemma ceil_mul_le (a b σ : ℕ) (hσ : 0 < σ) :
    ((⌈(a : ℝ) / σ⌉₊ * ⌈(b : ℝ) / σ⌉₊ : ℕ) : ℝ) ≤
      (a : ℝ) * b / (σ : ℝ) ^ 2 + a / σ + b / σ + 1 := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have ha : (0 : ℝ) ≤ a / σ := by positivity
  have hb : (0 : ℝ) ≤ b / σ := by positivity
  have h1 := Nat.ceil_lt_add_one ha
  have h2 := Nat.ceil_lt_add_one hb
  push_cast
  calc (⌈(a : ℝ) / σ⌉₊ : ℝ) * ⌈(b : ℝ) / σ⌉₊ ≤ (a / σ + 1) * (b / σ + 1) :=
        mul_le_mul h1.le h2.le (by positivity) (by positivity)
    _ = (a : ℝ) * b / (σ : ℝ) ^ 2 + a / σ + b / σ + 1 := by
        field_simp
        ring

/-- The general counting bound. -/
lemma probes_bound (φ : Grp M r →+ T) (U : Fin 3 → Finset (Grp M r)) {σ n : ℕ} (hσ : 0 < σ)
    (hn : ∀ i, (U i).card ≤ n)
    {parts₂ parts₃ : Finset (Finset (Grp M r))}
    (hb₂ : IsBlockCut φ (U 1) σ parts₂) (hb₃ : IsBlockCut φ (U 2) σ parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b)
    (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    ((probes φ (U 0) parts₂ parts₃ z).card : ℝ) ≤
      n * classCount (U 1) φ + 2 * (n : ℝ) ^ 2 / σ + countKer U φ / (σ : ℝ) ^ 2 := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hP := probes_le φ (U 0) (U 1) (U 2) hb₂ hb₃ z hz₂ hz₃
  set a₁ : T → ℕ := fun c => ((U 1).filter fun y => φ y = c).card with ha₁
  set a₂ : T → ℕ := fun c => ((U 2).filter fun y => φ y = c).card with ha₂
  have hP' : ((probes φ (U 0) parts₂ parts₃ z).card : ℝ) ≤
      ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ,
        ((a₁ c : ℝ) * a₂ (-(φ x + c)) / (σ : ℝ) ^ 2 + a₁ c / σ + a₂ (-(φ x + c)) / σ + 1) := by
    refine le_trans (Nat.cast_le.mpr hP) ?_
    push_cast
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun c _ => ?_
    have := ceil_mul_le (a₁ c) (a₂ (-(φ x + c))) σ hσ
    push_cast at this
    exact this
  -- the four sums
  have S1 : ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, ((a₁ c : ℝ) * a₂ (-(φ x + c))) =
      countKer U φ := by
    unfold countKer
    rw [card_filter_prod3]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    have := Finset.sum_comp (s := U 1) (fun c => (a₂ (-(φ x + c)) : ℝ)) (fun y => φ y)
    calc ∑ c ∈ (U 1).image φ, (a₁ c : ℝ) * a₂ (-(φ x + c))
        = ∑ y ∈ U 1, (a₂ (-(φ x + φ y)) : ℝ) := by
          rw [this]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [nsmul_eq_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [ha₂]
          simp only
          congr 2
          apply Finset.filter_congr
          intro w _
          rw [map_add, map_add, eq_neg_iff_add_eq_zero, add_comm (φ w)]
  have S2 : ∀ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₁ c : ℝ) ≤ n := by
    intro x _
    have := Finset.card_eq_sum_card_image (fun y => φ y) (U 1)
    have h : ∑ c ∈ (U 1).image φ, a₁ c ≤ n := by
      rw [ha₁]; simp only; rw [← this]; exact hn 1
    exact_mod_cast h
  have S3 : ∀ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₂ (-(φ x + c)) : ℝ) ≤ n := by
    intro x _
    have h : ∑ c ∈ (U 1).image φ, a₂ (-(φ x + c)) ≤ n := by
      rw [← Finset.sum_image (f := a₂) (g := fun c => -(φ x + c))]
      · rw [ha₂]
        simp only
        have := Finset.sum_card_fiberwise_eq_card_filter (U 2)
          (Finset.image (fun c => -(φ x + c)) ((U 1).image φ)) (fun y => φ y)
        convert (le_of_eq this).trans ((Finset.card_filter_le _ _).trans (hn 2))
      · intro c₁ _ c₂ _ hc
        simpa using hc
    exact_mod_cast h
  have hsplit : ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ,
        ((a₁ c : ℝ) * a₂ (-(φ x + c)) / (σ : ℝ) ^ 2 + a₁ c / σ + a₂ (-(φ x + c)) / σ + 1) =
      (∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, ((a₁ c : ℝ) * a₂ (-(φ x + c)))) / (σ : ℝ) ^ 2 +
      (∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₁ c : ℝ)) / σ +
      (∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₂ (-(φ x + c)) : ℝ)) / σ +
      ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (1 : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_div]
  rw [hsplit, S1] at hP'
  have T2 : ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₁ c : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc _ ≤ ∑ x ∈ U 0, (n : ℝ) := Finset.sum_le_sum S2
      _ = (U 0).card * n := by simp
      _ ≤ n * n := by gcongr; exact_mod_cast hn 0
      _ = _ := by ring
  have T3 : ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (a₂ (-(φ x + c)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc _ ≤ ∑ x ∈ U 0, (n : ℝ) := Finset.sum_le_sum S3
      _ = (U 0).card * n := by simp
      _ ≤ n * n := by gcongr; exact_mod_cast hn 0
      _ = _ := by ring
  have T4 : ∑ x ∈ U 0, ∑ c ∈ (U 1).image φ, (1 : ℝ) ≤ n * classCount (U 1) φ := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold classCount
    gcongr
    exact_mod_cast hn 0
  have e2 : (n : ℝ) ^ 2 / σ + (n : ℝ) ^ 2 / σ = 2 * (n : ℝ) ^ 2 / σ := by ring
  have d2 := div_le_div_of_nonneg_right T2 hσ'.le
  have d3 := div_le_div_of_nonneg_right T3 hσ'.le
  linarith

lemma countZero_le (U : Fin 3 → Finset (Grp M r)) {n : ℕ} (hn : ∀ i, (U i).card ≤ n) :
    (countZero U : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h : countZero U ≤ n * n := by
    unfold countZero
    rw [card_filter_prod3]
    calc _ ≤ ∑ a ∈ U 0, ∑ b ∈ U 1, 1 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          simp only [Finset.mem_filter] at hc₁ hc₂
          have := hc₁.2.trans hc₂.2.symm
          simpa using this
      _ = (U 0).card * (U 1).card := by simp
      _ ≤ n * n := Nat.mul_le_mul (hn 0) (hn 1)
  have : ((countZero U : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith

lemma sigma_pos {n : ℕ} {S U : Fin 3 → Finset (Grp M r)} (h : Subinst M r n S U) :
    0 < σ M n := by
  unfold σ
  apply Nat.le_floor
  have hR : (1 : ℝ) ≤ R M n := by
    have : 2 ≤ R M n := h.two_le.trans h.R_ge
    exact_mod_cast (by omega : 1 ≤ R M n)
  have hα : 0 ≤ α := by unfold α γ; norm_num
  simpa using Real.one_le_rpow hR hα

lemma card_U_le {n : ℕ} {S U : Fin 3 → Finset (Grp M r)} (h : Subinst M r n S U) (i : Fin 3) :
    (U i).card ≤ n := by
  obtain ⟨x, _, hx⟩ := h.isProfile i
  rw [hx]
  exact (Finset.card_filter_le _ _).trans (h.card_le i)

end Sol_BX_lemma_5

open BddExp3SUM in
theorem solution {M r n k q e p : ℕ} {S U : Fin 3 → Finset (Grp M r)}
    (h : Cert M r n S U k q e p) (u : Fin (k + q) → Grp M r)
    (parts₂ parts₃ : Finset (Finset (Grp M r)))
    (hb₂ : IsBlockCut (piHash h.p_dvd e u) (U 1) (σ M n) parts₂)
    (hb₃ : IsBlockCut (piHash h.p_dvd e u) (U 2) (σ M n) parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b) (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    ((probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z).card : ℝ) ≤
      n * classCount (U 1) (piHash h.p_dvd e u) + 2 * (n : ℝ) ^ 2 / σ M n +
        countKer U (piHash h.p_dvd e u) / (σ M n : ℝ) ^ 2 ∧
    (GoodEvent n U (piHash h.p_dvd e u) (KHash e u) →
      ((probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z).card : ℝ) ≤
        Acoef M * (n : ℝ) ^ 2 / σ M n) := by
  have hσ := Sol_BX_lemma_5.sigma_pos h.toSubinst
  have hn := Sol_BX_lemma_5.card_U_le h.toSubinst
  have h1 := Sol_BX_lemma_5.probes_bound (piHash h.p_dvd e u) U hσ hn hb₂ hb₃ z hz₂ hz₃
  refine ⟨h1, fun hG => ?_⟩
  have hσ' : (0 : ℝ) < σ M n := by exact_mod_cast hσ
  have hσ1 : (1 : ℝ) ≤ σ M n := by exact_mod_cast hσ
  have hZ := Sol_BX_lemma_5.countZero_le U hn
  have hK := hG.2
  have hcc := (lemma_3 h u 1).1
  set s : ℝ := (σ M n : ℝ)
  set N : ℝ := (n : ℝ)
  set L : ℝ := (Lcard M : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  -- countKer / s^2 ≤ (N^2 + 24 L N^2) / s
  have hK' : (countKer U (piHash h.p_dvd e u) : ℝ) / s ^ 2 ≤ (N ^ 2 + 24 * L * N ^ 2) / s := by
    rw [div_le_div_iff₀ (by positivity) hσ']
    have hKle : (countKer U (piHash h.p_dvd e u) : ℝ) ≤ N ^ 2 + 24 * L * s * N ^ 2 := by linarith
    have : (N ^ 2 + 24 * L * s * N ^ 2) * s ≤ (N ^ 2 + 24 * L * N ^ 2) * s ^ 2 := by
      have e : (N ^ 2 + 24 * L * N ^ 2) * s ^ 2 - (N ^ 2 + 24 * L * s * N ^ 2) * s =
          N ^ 2 * s * (s - 1) := by ring
      have := mul_nonneg (mul_nonneg (sq_nonneg N) hσ'.le) (sub_nonneg.mpr hσ1)
      linarith
    nlinarith
  have hcc' : N * classCount (U 1) (piHash h.p_dvd e u) ≤ (M : ℝ) ^ 2 * N ^ 2 / s := by
    calc N * classCount (U 1) (piHash h.p_dvd e u) ≤ N * ((M : ℝ) ^ 2 * N / s) :=
          mul_le_mul_of_nonneg_left hcc.le hN
      _ = _ := by ring
  have hA : (Acoef M : ℝ) * N ^ 2 / s =
      (M : ℝ) ^ 2 * N ^ 2 / s + 2 * N ^ 2 / s + (N ^ 2 + 24 * L * N ^ 2) / s := by
    unfold Acoef
    push_cast
    ring
  rw [hA]
  linarith
