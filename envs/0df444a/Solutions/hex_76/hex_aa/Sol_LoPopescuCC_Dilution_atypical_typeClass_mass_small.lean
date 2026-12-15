-- Prove2me | solution 1 for LoPopescuCC.Dilution.atypical_typeClass_mass_small
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:47:24.715546+00:00
-- url     : https://prove2.me/submissions/253e4270-3fc5-40b6-b1a6-a8c12b1b1a2e

import Mathlib
import Definitions.hex_0a.hex_1a.Def_FuchsVdGraaf_entropy
import Definitions.hex_98.hex_47.Def_LoPopescuCC_Dilution_typeClassCard

open LoPopescuCC.Dilution

lemma prod_eq_prod_pow_typeCount {k N : ℕ} {M : Type*} [CommMonoid M] (f : Fin k → M)
    (x : Fin N → Fin k) : ∏ j, f (x j) = ∏ i, f i ^ typeCount x i := by
  rw [← Finset.prod_fiberwise Finset.univ x (fun j => f (x j))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f i) (fun j hj => by simp at hj; simp [hj]),
    Finset.prod_const]
  rfl

lemma sum_prod_factor {k N : ℕ} (w : Fin N → Fin k → ℝ) :
    ∑ x : Fin N → Fin k, ∏ j, w j (x j) = ∏ j, ∑ i, w j i := by
  rw [Finset.prod_univ_sum]; simp

lemma variance_sum {k N : ℕ} (p Y : Fin k → ℝ) (hsum : ∑ i, p i = 1) (hY : ∑ i, p i * Y i = 0) :
    ∑ x : Fin N → Fin k, (∏ j, p (x j)) * (∑ j, Y (x j)) ^ 2 = N * ∑ i, p i * Y i ^ 2 := by
  classical
  have h1 : ∀ x : Fin N → Fin k, (∏ j, p (x j)) * (∑ j, Y (x j)) ^ 2 =
      ∑ j, ∑ l, ∏ m, (p (x m) * ((if m = j then Y (x m) else 1) * (if m = l then Y (x m) else 1))) := by
    intro x
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  have h2 : ∀ j l : Fin N, ∑ x : Fin N → Fin k, ∏ m, (p (x m) *
      ((if m = j then Y (x m) else 1) * (if m = l then Y (x m) else 1))) =
      if j = l then ∑ i, p i * Y i ^ 2 else 0 := by
    intro j l
    rw [sum_prod_factor (fun m i => p i * ((if m = j then Y i else 1) * (if m = l then Y i else 1)))]
    split_ifs with hjl
    · subst hjl
      rw [Finset.prod_eq_single j]
      · simp [sq]
      · intro m _ hm; simp [hm, hsum]
      · simp
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hjl, hY]
  simp_rw [h2]
  simp

lemma cheb {k N : ℕ} (p Y : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hY : ∑ i, p i * Y i = 0) (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    ∑ x : Fin N → Fin k, (if c * Real.sqrt N < |∑ j, Y (x j)| then ∏ j, p (x j) else 0) ≤
      (∑ i, p i * Y i ^ 2) / c ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcN : 0 < c ^ 2 * N := by positivity
  have key : ∀ x : Fin N → Fin k, (if c * Real.sqrt N < |∑ j, Y (x j)| then ∏ j, p (x j) else 0) ≤
      (∏ j, p (x j)) * (∑ j, Y (x j)) ^ 2 / (c ^ 2 * N) := by
    intro x
    have hP : 0 ≤ ∏ j, p (x j) := Finset.prod_nonneg fun j _ => hp _
    split_ifs with h
    · rw [le_div_iff₀ hcN]
      have : c ^ 2 * N ≤ (∑ j, Y (x j)) ^ 2 := by
        have h0 : 0 ≤ c * Real.sqrt N := by positivity
        have := mul_self_lt_mul_self h0 h
        rw [← sq_abs (∑ j, Y (x j))]
        nlinarith [Real.sq_sqrt hNr.le]
      nlinarith
    · positivity
  calc _ ≤ ∑ x : Fin N → Fin k, (∏ j, p (x j)) * (∑ j, Y (x j)) ^ 2 / (c ^ 2 * N) :=
        Finset.sum_le_sum fun x _ => key x
    _ = (∑ i, p i * Y i ^ 2) / c ^ 2 := by
        rw [← Finset.sum_div, variance_sum p Y hsum hY]
        field_simp

lemma type_mass {k N : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (η : ℝ) (hη : 0 ≤ η) :
    ∑ x : Fin N → Fin k, (if (∑ y ∈ Finset.univ.filter (fun y : Fin N → Fin k =>
        typeCount y = typeCount x), ∏ j, p (y j)) < η then ∏ j, p (x j) else 0) ≤
      ((N : ℝ) + 1) ^ k * η := by
  classical
  set Qn : (Fin k → ℕ) → ℝ := fun n =>
    ∑ y ∈ Finset.univ.filter (fun y : Fin N → Fin k => typeCount y = n), ∏ j, p (y j) with hQn
  let t : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Finset.range (N + 1)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Fin k)), typeCount x ∈ t := by
    intro x _
    simp only [t, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have : typeCount x i ≤ N := by
      unfold typeCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ n ∈ t, η := by
        refine Finset.sum_le_sum fun n _ => ?_
        have : ∀ x ∈ Finset.univ.filter (fun x : Fin N → Fin k => typeCount x = n),
            (if (∑ y ∈ Finset.univ.filter (fun y : Fin N → Fin k =>
              typeCount y = typeCount x), ∏ j, p (y j)) < η then ∏ j, p (x j) else 0) =
            if Qn n < η then ∏ j, p (x j) else 0 := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          rw [hx.2]
        rw [Finset.sum_congr rfl this]
        split_ifs with h
        · exact h.le
        · simp [hη]
    _ = ((N : ℝ) + 1) ^ k * η := by
        simp [t, Finset.card_range]

lemma logb_succ_le (N : ℕ) : Real.logb 2 ((N : ℝ) + 1) ≤ 3 * Real.sqrt N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt N + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hN, Real.sqrt_nonneg (N : ℝ)]
  have hpos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlog : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt N := by
    have e : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith

theorem solution {k : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∑ x : Fin N → Fin k, if C * Real.sqrt N < |Real.logb 2 (typeClassCard x) - N * FuchsVdGraaf.entropy p| then ∏ j, p (x j) else 0) < ε := by
  classical
  set H := FuchsVdGraaf.entropy p with hH
  set Y : Fin k → ℝ := fun i => -Real.logb 2 (p i) - H with hYdef
  have hY : ∑ i, p i * Y i = 0 := by
    simp only [hYdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hH,
      FuchsVdGraaf.entropy]
    simp [Finset.sum_neg_distrib]
  set σ2 := ∑ i, p i * Y i ^ 2 with hσ2
  have hσ2nn : 0 ≤ σ2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  set c := Real.sqrt (4 * σ2 / ε) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hcσ : σ2 / c ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * σ2 / ε ≤ c ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ 4 * σ2 / ε by positivity)
      nlinarith [Real.sqrt_nonneg (4 * σ2 / ε)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  set A := |Real.logb 2 (ε / 2)| with hA
  refine ⟨c + A + 3 * k + 1, by positivity, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : ∀ x : Fin 0 → Fin k, typeClassCard x = 1 := by
      intro x
      unfold typeClassCard
      rw [Finset.card_eq_one]
      exact ⟨x, by ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨fun _ => Subsingleton.elim y x, fun _ => by rw [Subsingleton.elim y x]⟩⟩
    simp [this, hε]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  set P : (Fin N → Fin k) → ℝ := fun x => ∏ j, p (x j) with hPdef
  have hPnn : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun j _ => hp _
  set Q : (Fin N → Fin k) → ℝ := fun x => ∑ y ∈ Finset.univ.filter (fun y : Fin N → Fin k =>
        typeCount y = typeCount x), ∏ j, p (y j) with hQdef
  set η : ℝ := (ε / 2) / ((N : ℝ) + 1) ^ k with hη
  have hη0 : 0 < η := by positivity
  have hQ : ∀ x, Q x = typeClassCard x * P x := by
    intro x
    simp only [hQdef, typeClassCard]
    rw [Finset.sum_congr rfl (g := fun _ => P x)]
    · simp
    · intro y hy
      simp only [Finset.mem_filter] at hy
      simp only [hPdef]
      rw [prod_eq_prod_pow_typeCount p y, prod_eq_prod_pow_typeCount p x, hy.2]
  have hsumP : ∑ x, P x = 1 := by
    simp only [hPdef]
    rw [sum_prod_factor (fun _ i => p i)]
    simp [hsum]
  have hQ1 : ∀ x, Q x ≤ 1 := by
    intro x
    rw [← hsumP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun y _ _ => hPnn y)
  -- the good case
  have good : ∀ x, P x ≠ 0 → |∑ j, Y (x j)| ≤ c * Real.sqrt N → η ≤ Q x →
      |Real.logb 2 (typeClassCard x) - N * H| ≤ (c + A + 3 * k) * Real.sqrt N := by
    intro x hP hS hQη
    have hPpos : 0 < P x := lt_of_le_of_ne (hPnn x) (Ne.symm hP)
    have hpj : ∀ j, p (x j) ≠ 0 := by
      intro j hj; apply hP; simp only [hPdef]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hQpos : 0 < Q x := lt_of_lt_of_le hη0 hQη
    have hcard : (typeClassCard x : ℝ) = Q x / P x := by
      rw [hQ x]; field_simp
    have hlogP : Real.logb 2 (P x) = ∑ j, Real.logb 2 (p (x j)) := by
      simp only [hPdef, Real.logb, Real.log_prod (fun j _ => hpj j), Finset.sum_div]
    have hS' : ∑ j, Y (x j) = -Real.logb 2 (P x) - N * H := by
      simp [hYdef, hlogP, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have e : Real.logb 2 (typeClassCard x) - N * H = Real.logb 2 (Q x) + ∑ j, Y (x j) := by
      rw [hcard, Real.logb_div hQpos.ne' hP, hS']; ring
    have hup : Real.logb 2 (Q x) ≤ 0 := Real.logb_nonpos (by norm_num) hQpos.le (hQ1 x)
    have hlo : -(A + 3 * k) * Real.sqrt N ≤ Real.logb 2 (Q x) := by
      have h1 : Real.logb 2 η ≤ Real.logb 2 (Q x) :=
        Real.logb_le_logb_of_le (by norm_num) hη0 hQη
      have h2 : Real.logb 2 η = Real.logb 2 (ε / 2) - k * Real.logb 2 ((N : ℝ) + 1) := by
        rw [hη, Real.logb_div (by positivity) (by positivity), Real.logb_pow]
      have h3 := logb_succ_le N
      have h4 : -A ≤ Real.logb 2 (ε / 2) := neg_abs_le _
      have hA0 : 0 ≤ A := abs_nonneg _
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [e, abs_le]
    have := abs_le.mp hS
    constructor <;> nlinarith
  have hpt : ∀ x : Fin N → Fin k,
      (if (c + A + 3 * k + 1) * Real.sqrt N < |Real.logb 2 (typeClassCard x) - N * H| then P x else 0)
        ≤ (if c * Real.sqrt N < |∑ j, Y (x j)| then P x else 0) + (if Q x < η then P x else 0) := by
    intro x
    have hsq : 0 < Real.sqrt (N : ℝ) := by linarith
    split_ifs with h1 h2 h3 h3 <;> try linarith [hPnn x]
    by_cases hP : P x = 0
    · simp [hP]
    · have := good x hP (not_lt.mp h2) (not_lt.mp h3)
      nlinarith
  calc _ ≤ ∑ x : Fin N → Fin k, ((if c * Real.sqrt N < |∑ j, Y (x j)| then P x else 0) +
        (if Q x < η then P x else 0)) := Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x : Fin N → Fin k, (if c * Real.sqrt N < |∑ j, Y (x j)| then P x else 0)) +
        ∑ x : Fin N → Fin k, (if Q x < η then P x else 0) := Finset.sum_add_distrib
    _ ≤ σ2 / c ^ 2 + ((N : ℝ) + 1) ^ k * η := by
        gcongr
        · exact cheb p Y hp hsum hY hN c hc0
        · exact type_mass p hp η hη0.le
    _ < ε := by
        rw [hη, mul_div_cancel₀ _ (by positivity)]
        linarith
