-- Prove2me | solution 2 for CommThresholdPR.StrongConverse.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:36.400128+00:00
-- url     : https://prove2.me/submissions/d2f2b51b-7296-41d9-9731-5ae1919792ac

import Theorems.hex_cb.hex_00.Thm_CommThresholdPR_StrongConverse_proposition_7_1
import Theorems.hex_da.hex_c3.Thm_CommThresholdPR_StrongConverse_proposition_7_2
import Theorems.hex_95.hex_18.Thm_CommThresholdPR_StrongConverse_threshold_basic_facts
import Theorems.hex_7c.hex_37.Thm_OAI_EntropyRateDimension_FiniteEntropy_binEntropy_bits_le_three_sqrt

open CommThresholdPR.StrongConverse

namespace CTMainAux

theorem binEnt_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    WildeQIT.binaryEntropy t ≤ 3 * Real.sqrt t := by
  have h := OAI.EntropyRateDimension.FiniteEntropy.binEntropy_bits_le_three_sqrt h0 h1
  have heq : WildeQIT.binaryEntropy t = Real.binEntropy t / Real.log 2 := by
    unfold WildeQIT.binaryEntropy Real.binEntropy Real.logb
    rw [Real.log_inv, Real.log_inv]; ring
  rw [heq]; exact h

theorem log_two_lt : Real.log 2 < 0.6932 := by
  have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `-logb 2 (1-ε) ≥ ε / ln 2`. -/
theorem neg_logb_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ε / Real.log 2 ≤ -Real.logb 2 (1 - ε) := by
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 - ε by linarith)
  unfold Real.logb
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le

/-- `2 + L / (-logb 2 (1-ε)) ≤ 5 L / e` when `ε = e / c` with `c ∈ {3,4}`-type constants;
stated with a generic factor `k ≤ 4` and `e ≤ 1 ≤ L`. -/
theorem coeff_le {e L ε k : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hL : 1 ≤ L) (hk : 0 < k)
    (hk4 : k ≤ 4) (hε : ε = e / k) (hε1 : ε < 1) :
    2 + L / (-Real.logb 2 (1 - ε)) ≤ 5 * L / e := by
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hneg := neg_logb_ge hε0 hε1
  have hpos : 0 < ε / Real.log 2 := div_pos hε0 log_two_pos'
  have h1 : L / (-Real.logb 2 (1 - ε)) ≤ L / (ε / Real.log 2) :=
    div_le_div_of_nonneg_left (by linarith) hpos hneg
  have h2 : L / (ε / Real.log 2) = k * Real.log 2 * L / e := by
    rw [hε]; field_simp
  have hl := log_two_lt
  have h3 : k * Real.log 2 * L / e ≤ 2.7728 * L / e := by
    apply div_le_div_of_nonneg_right _ he0.le
    have : k * Real.log 2 ≤ 2.7728 := by nlinarith [log_two_pos']
    nlinarith
  have h4 : 2 ≤ 2 * L / e := by
    rw [le_div_iff₀ he0]; nlinarith
  have h5 : 2 * L / e + 2.7728 * L / e ≤ 5 * L / e := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ he0.le; nlinarith
  linarith

theorem sqrt_log_two_lt : Real.sqrt (Real.log 2) < 0.8326 := by
  rw [Real.sqrt_lt' (by norm_num)]; have := log_two_lt; nlinarith

theorem sqrt_five_lt : Real.sqrt 5 < 2.2361 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `(1 - R/C) √(R+a) ≤ √a + b/√R`. -/
theorem mix_bound {R C a b : ℝ} (hR : 0 < R) (hRC : R < C) (hC : C ≤ R + a + b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - R / C) * Real.sqrt (R + a) ≤ Real.sqrt a + b / Real.sqrt R := by
  have hC0 : 0 < C := lt_trans hR hRC
  have hs : 0 < Real.sqrt (R + a) := Real.sqrt_pos.2 (by linarith)
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have h1 : 1 - R / C ≤ (a + b) / (R + a + b) := by
    have h1a : R / (R + a + b) ≤ R / C := div_le_div_of_nonneg_left hR.le hC0 hC
    have h1b : 1 - R / (R + a + b) = (a + b) / (R + a + b) := by
      field_simp; ring
    linarith
  have h2 : (a + b) / (R + a + b) * Real.sqrt (R + a) ≤ (a + b) / Real.sqrt (R + a) := by
    have hsq : Real.sqrt (R + a) * Real.sqrt (R + a) = R + a := Real.mul_self_sqrt (by linarith)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hs]
    have : (a + b) * Real.sqrt (R + a) * Real.sqrt (R + a) = (a + b) * (R + a) := by
      rw [mul_assoc, hsq]
    rw [this]; nlinarith
  have h3 : a / Real.sqrt (R + a) ≤ Real.sqrt a := by
    rw [div_le_iff₀ hs]
    have := Real.sqrt_le_sqrt (show a ≤ R + a by linarith)
    have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
    nlinarith [Real.sqrt_nonneg a]
  have h4 : b / Real.sqrt (R + a) ≤ b / Real.sqrt R :=
    div_le_div_of_nonneg_left hb hsR (Real.sqrt_le_sqrt (by linarith))
  have h5 : 0 ≤ 1 - R / C := by
    rw [sub_nonneg, div_le_one hC0]; exact hRC.le
  calc (1 - R / C) * Real.sqrt (R + a) ≤ (a + b) / (R + a + b) * Real.sqrt (R + a) :=
        mul_le_mul_of_nonneg_right h1 hs.le
    _ ≤ (a + b) / Real.sqrt (R + a) := h2
    _ = a / Real.sqrt (R + a) + b / Real.sqrt (R + a) := by rw [add_div]
    _ ≤ Real.sqrt a + b / Real.sqrt R := add_le_add h3 h4


theorem two_zpow : (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num

/-- Combining the two branches of Proposition 7.1. -/
theorem err_from_71 {err ε δ R a b C : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hCb : C ≤ R + a + b) (hle : C ≤ R → err ≤ ε + δ)
    (hlt : R < C → err ≤ ε + δ + 2 * (1 - R / C) * Real.sqrt (Real.log 2 * (R + a))) :
    err ≤ ε + δ + 2 * Real.sqrt (Real.log 2) * (Real.sqrt a + b / Real.sqrt R) := by
  have hextra : 0 ≤ 2 * Real.sqrt (Real.log 2) * (Real.sqrt a + b / Real.sqrt R) := by
    positivity
  rcases le_or_gt C R with hCR | hCR
  · have := hle hCR; linarith
  · have h := hlt hCR
    have hmb := mix_bound hR hCR hCb ha hb
    rw [Real.sqrt_mul log_two_pos'.le] at h
    have h5 : 0 ≤ 1 - R / C := by
      rw [sub_nonneg, div_le_one (lt_trans hR hCR)]; exact hCR.le
    have h6 := mul_le_mul_of_nonneg_left hmb (Real.sqrt_nonneg (Real.log 2))
    have h7 : 2 * (1 - R / C) * (Real.sqrt (Real.log 2) * Real.sqrt (R + a)) =
        2 * (Real.sqrt (Real.log 2) * ((1 - R / C) * Real.sqrt (R + a))) := by ring
    have h8 : 2 * Real.sqrt (Real.log 2) * (Real.sqrt a + b / Real.sqrt R) =
        2 * (Real.sqrt (Real.log 2) * (Real.sqrt a + b / Real.sqrt R)) := by ring
    linarith

/-- The positive-rate contradiction (paper p. 24–25). -/
theorem pos_case {err R L Lin t δ c h : ℝ} (herr0 : 0 < err) (herr1 : err ≤ 1) (hR : 0 < R)
    (hL : 1 ≤ L) (hLin : 0 ≤ Lin) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2 ^ 28 * (err ^ 3 / L))
    (ht2 : t < 1 / 2 ^ 28 * (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Real.sqrt t) (hh : h ≤ 3 * Real.sqrt δ) (hh0 : 0 ≤ h)
    (hc : c ≤ 5 * L / err) (hc0 : 0 ≤ c)
    (hmain : err ≤ err / 4 + δ + 2 * Real.sqrt (Real.log 2) *
      (Real.sqrt (c * t) + (2 * Lin * δ + 4 * h) / Real.sqrt R)) : False := by
  have hL0 : 0 < L := by linarith
  have hLin1 : 0 < 1 + Lin := by linarith
  set u := Real.sqrt (L * t / err) with hu
  set s := Real.sqrt (Real.sqrt t) with hs
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = Real.sqrt t := Real.mul_self_sqrt (Real.sqrt_nonneg t)
  have ht1' : t ≤ 1 := by
    have : err ^ 3 / L ≤ 1 := by
      rw [div_le_one hL0]; nlinarith [pow_le_one₀ herr0.le herr1 (n := 3)]
    nlinarith
  have hsqt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1'
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hsqt1
  -- √t ≤ u
  have hLe : 1 ≤ L / err := by rw [le_div_iff₀ herr0]; linarith
  have htu : Real.sqrt t ≤ u := by
    apply Real.sqrt_le_sqrt
    rw [mul_div_right_comm]; nlinarith
  -- √(c t) ≤ √5 u
  have hct : Real.sqrt (c * t) ≤ Real.sqrt 5 * u := by
    rw [hu, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have : c * t ≤ 5 * L / err * t := mul_le_mul_of_nonneg_right hc ht0
    calc c * t ≤ 5 * L / err * t := this
      _ = 5 * (L * t / err) := by ring
  -- b ≤ 12 (1+Lin) s
  have hδs : Real.sqrt δ ≤ s := Real.sqrt_le_sqrt hδ
  have hb : 2 * Lin * δ + 4 * h ≤ 12 * (1 + Lin) * s := by
    have h1 : δ ≤ s := by
      calc δ ≤ Real.sqrt t := hδ
        _ = s * s := hss.symm
        _ ≤ s := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left h1 hLin
    have e2 := mul_nonneg hLin hs0
    have e3 : h ≤ 3 * s := hh.trans (by linarith)
    linarith
  -- u < 2^-14 err
  have hu2 : u < err / 2 ^ 14 := by
    rw [hu, Real.sqrt_lt' (by positivity)]
    rw [div_lt_iff₀ herr0]
    have : L * t < L * (1 / 2 ^ 28 * (err ^ 3 / L)) := by nlinarith
    have h2 : L * (1 / 2 ^ 28 * (err ^ 3 / L)) = err ^ 3 / 2 ^ 28 := by field_simp
    nlinarith
  -- s < 2^-7 err √R / (1+Lin)
  have hsR : s * (1 + Lin) < err * Real.sqrt R / 2 ^ 7 := by
    by_contra hcon
    push Not at hcon
    have hw0 : 0 ≤ err * Real.sqrt R / 2 ^ 7 := by positivity
    have h4 := pow_le_pow_left₀ hw0 hcon 4
    have hs4 : s ^ 4 = t := by
      have : s ^ 4 = (s * s) * (s * s) := by ring
      rw [this, hss, Real.mul_self_sqrt ht0]
    have hR2 : Real.sqrt R ^ 4 = R ^ 2 := by
      have : Real.sqrt R ^ 4 = (Real.sqrt R ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hR.le]
    have : (s * (1 + Lin)) ^ 4 = t * (1 + Lin) ^ 4 := by rw [mul_pow, hs4]
    rw [this, div_pow, mul_pow, hR2] at h4
    have h5 : t < 1 / 2 ^ 28 * (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) := ht2
    have h6 : 1 / 2 ^ 28 * (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) * (1 + Lin) ^ 4 =
        err ^ 4 * R ^ 2 / (2 ^ 7) ^ 4 := by field_simp
    have h7 : t * (1 + Lin) ^ 4 < 1 / 2 ^ 28 * (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) * (1 + Lin) ^ 4 :=
      mul_lt_mul_of_pos_right h5 (by positivity)
    linarith
  have hsqR : 0 < Real.sqrt R := Real.sqrt_pos.2 hR
  have hbR : (2 * Lin * δ + 4 * h) / Real.sqrt R ≤ 12 * err / 2 ^ 7 := by
    rw [div_le_iff₀ hsqR]
    have : 12 * (1 + Lin) * s ≤ 12 * (err * Real.sqrt R / 2 ^ 7) := by nlinarith
    calc 2 * Lin * δ + 4 * h ≤ 12 * (1 + Lin) * s := hb
      _ ≤ 12 * (err * Real.sqrt R / 2 ^ 7) := this
      _ = 12 * err / 2 ^ 7 * Real.sqrt R := by ring
  have hl := sqrt_log_two_lt
  have h5 := sqrt_five_lt
  have hl0 := Real.sqrt_nonneg (Real.log 2)
  have hsum : Real.sqrt (c * t) + (2 * Lin * δ + 4 * h) / Real.sqrt R ≤
      2.2361 * u + 12 * err / 2 ^ 7 := by
    have := mul_le_mul_of_nonneg_right h5.le hu0
    linarith
  have hsum0 : 0 ≤ Real.sqrt (c * t) + (2 * Lin * δ + 4 * h) / Real.sqrt R := by positivity
  have hfin : 2 * Real.sqrt (Real.log 2) *
      (Real.sqrt (c * t) + (2 * Lin * δ + 4 * h) / Real.sqrt R) ≤
      2 * 0.8326 * (2.2361 * u + 12 * err / 2 ^ 7) := by
    have := mul_le_mul hl.le hsum hsum0 (by norm_num)
    linarith
  linarith

/-- The zero-rate contradiction (paper p. 25). -/
theorem zero_case {η L t δ c : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (ht0 : 0 ≤ t)
    (ht : t < η ^ 3 / (128 * L)) (hδ : δ ≤ Real.sqrt t) (hc : c ≤ 5 * L / η) (hc0 : 0 ≤ c)
    (hmain : η ≤ η / 3 + δ + 2 * Real.sqrt (Real.log 2 * (c * t))) : False := by
  have hL0 : 0 < L := by linarith
  set u := Real.sqrt (L * t / η) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hLe : 1 ≤ L / η := by rw [le_div_iff₀ hη0]; linarith
  have htu : Real.sqrt t ≤ u := by
    apply Real.sqrt_le_sqrt
    rw [mul_div_right_comm]; nlinarith
  have hct : Real.sqrt (Real.log 2 * (c * t)) ≤ Real.sqrt (Real.log 2) * (Real.sqrt 5 * u) := by
    rw [hu, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul log_two_pos'.le]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ log_two_pos'.le
    have : c * t ≤ 5 * L / η * t := mul_le_mul_of_nonneg_right hc ht0
    calc c * t ≤ 5 * L / η * t := this
      _ = 5 * (L * t / η) := by ring
  have hu2 : 25 * u ^ 2 < 4 / 9 * η ^ 2 := by
    rw [hu, Real.sq_sqrt (by positivity)]
    have : L * t < L * (η ^ 3 / (128 * L)) := by nlinarith
    have h2 : L * (η ^ 3 / (128 * L)) = η ^ 3 / 128 := by field_simp
    have h3 : L * t / η < η ^ 2 / 128 := by
      rw [div_lt_iff₀ hη0]; nlinarith
    nlinarith
  have hu3 : 5 * u < 2 / 3 * η := by
    by_contra hcon; push Not at hcon; nlinarith
  have hl := sqrt_log_two_lt
  have h5 := sqrt_five_lt
  have hl0 := Real.sqrt_nonneg (Real.log 2)
  have h6 : Real.sqrt (Real.log 2) * (Real.sqrt 5 * u) ≤ 0.8326 * (2.2361 * u) := by
    apply mul_le_mul hl.le _ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right h5.le hu0
  nlinarith

/-- `p = 2^{-n t}` with `t = logb 2 (1/p) / n`. -/
theorem p_le_of_t {p κ : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (hp : 0 < p)
    (h : κ ≤ Real.logb 2 (1 / p) / n) : p ≤ (2 : ℝ) ^ (-(n : ℝ) * κ) := by
  have hpt : p = (2 : ℝ) ^ (-(n : ℝ) * (Real.logb 2 (1 / p) / n)) := by
    rw [show -(n : ℝ) * (Real.logb 2 (1 / p) / n) = -Real.logb 2 (1 / p) by field_simp]
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    field_simp
  rw [hpt]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := mul_le_mul_of_nonneg_left h hn.le
  nlinarith

theorem delta_eq (n : ℕ) (hn : 0 < (n : ℝ)) (p : ℝ) :
    delta n p = Real.sqrt (Real.log 2 / 2 * (Real.logb 2 (1 / p) / n)) := by
  unfold delta; congr 1; field_simp

theorem delta_le_sqrt {n : ℕ} (hn : 0 < (n : ℝ)) {p : ℝ} (ht0 : 0 ≤ Real.logb 2 (1 / p) / n) :
    delta n p ≤ Real.sqrt (Real.logb 2 (1 / p) / n) := by
  rw [delta_eq n hn]; apply Real.sqrt_le_sqrt; have := log_two_lt; nlinarith

theorem delta_le_half {n : ℕ} (hn : 0 < (n : ℝ)) {p : ℝ} (ht : Real.logb 2 (1 / p) / n ≤ 1 / 4) :
    delta n p ≤ 1 / 2 := by
  rw [delta_eq n hn]
  have hl := log_two_lt
  have : Real.log 2 / 2 * (Real.logb 2 (1 / p) / n) ≤ 1 / 4 := by
    rcases le_or_gt (Real.logb 2 (1 / p) / n) 0 with h | h
    · have := log_two_pos'; nlinarith
    · nlinarith
  calc Real.sqrt (Real.log 2 / 2 * (Real.logb 2 (1 / p) / n)) ≤ Real.sqrt (1 / 4) :=
        Real.sqrt_le_sqrt this
    _ = 1 / 2 := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem t_nonneg {n : ℕ} (hn : 0 < (n : ℝ)) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ Real.logb 2 (1 / p) / n := by
  apply div_nonneg _ hn.le
  apply Real.logb_nonneg (by norm_num); rw [le_div_iff₀ hp0]; linarith

end CTMainAux

open CTMainAux in
theorem solution {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (R : ℝ) (hR : 0 ≤ R) (hbelow : R < informationComplexity g μ 0) :
    0 < errorAtRate g μ R ∧ errorAtRate g μ 0 = gap g μ ∧
    gap g μ = 1 - gameValue g μ ∧ 0 < exponent g μ R ∧
    (0 < R → exponent g μ R = (2 : ℝ) ^ (-28 : ℤ) *
      min (errorAtRate g μ R ^ 3 / logOutput A B)
        (errorAtRate g μ R ^ 4 * R ^ 2 / (1 + logInput X Y) ^ 4)) ∧
    (R = 0 → exponent g μ R = gap g μ ^ 3 / (128 * logOutput A B)) ∧
    ∀ (n : ℕ), 0 < n →
      ∀ piN : Protocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
      (piN.cost : ℝ) ≤ n * R →
      1 - protocolError (repeated g n) (inputPower μ n) piN ≤
        (2 : ℝ) ^ (-(n : ℝ) * exponent g μ R) := by
  obtain ⟨h72pos, h72zero⟩ := proposition_7_2 g μ
  obtain ⟨hLout, herr1⟩ := threshold_basic_facts g μ R hR hbelow
  have herrpos : 0 < errorAtRate g μ R := h72pos R hR hbelow
  have hIC0 : 0 < informationComplexity g μ 0 := lt_of_le_of_lt hR hbelow
  have hgappos : 0 < gap g μ := by
    rw [← h72zero]; exact h72pos 0 le_rfl hIC0
  have hgap1 : gap g μ ≤ 1 := by
    rw [← h72zero]; exact (threshold_basic_facts g μ 0 le_rfl hIC0).2
  have hLin : 0 ≤ logInput X Y := by
    unfold logInput
    apply Real.logb_nonneg (by norm_num)
    have h1 : 1 ≤ Fintype.card X := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card Y := Fintype.card_pos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hexpR : 0 < R → exponent g μ R = (2 : ℝ) ^ (-28 : ℤ) *
      min (errorAtRate g μ R ^ 3 / logOutput A B)
        (errorAtRate g μ R ^ 4 * R ^ 2 / (1 + logInput X Y) ^ 4) := by
    intro hR0; unfold exponent; rw [if_neg hR0.ne']
  have hexp0 : R = 0 → exponent g μ R = gap g μ ^ 3 / (128 * logOutput A B) := by
    intro hR0; unfold exponent; rw [if_pos hR0]
  suffices H : 0 < exponent g μ R ∧ ∀ (n : ℕ), 0 < n →
      ∀ piN : Protocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
      (piN.cost : ℝ) ≤ n * R →
      1 - protocolError (repeated g n) (inputPower μ n) piN ≤
        (2 : ℝ) ^ (-(n : ℝ) * exponent g μ R) from
    ⟨herrpos, h72zero, rfl, H.1, hexpR, hexp0, H.2⟩
  -- abstract the real quantities
  generalize hE : errorAtRate g μ R = err at herrpos herr1 hexpR
  generalize hLo : logOutput A B = L at hLout hexpR hexp0
  generalize hLi : logInput X Y = Lin at hLin hexpR
  generalize hK : exponent g μ R = κ at hexpR hexp0 ⊢
  generalize hG : gap g μ = η at hgappos hgap1 hexp0
  have hL0 : 0 < L := by linarith
  have hLin1 : 0 < 1 + Lin := by linarith
  have hκpos : 0 < κ := by
    rcases hR.lt_or_eq with hR0 | hR0
    · rw [hexpR hR0, two_zpow]
      apply mul_pos (by positivity)
      apply lt_min <;> positivity
    · rw [hexp0 hR0.symm]; positivity
  have hκ1 : κ ≤ 1 / 128 := by
    rcases hR.lt_or_eq with hR0 | hR0
    · rw [hexpR hR0, two_zpow]
      have hm : min (err ^ 3 / L) (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) ≤ 1 := by
        refine (min_le_left _ _).trans ?_
        rw [div_le_one hL0]
        have : err ^ 3 ≤ 1 := pow_le_one₀ herrpos.le herr1
        linarith
      have : (0 : ℝ) ≤ min (err ^ 3 / L) (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) := by
        apply le_min <;> positivity
      nlinarith
    · rw [hexp0 hR0.symm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : η ^ 3 ≤ 1 := pow_le_one₀ hgappos.le hgap1
      nlinarith
  refine ⟨hκpos, ?_⟩
  intro n hn piN hcost
  set p := 1 - protocolError (repeated g n) (inputPower μ n) piN with hp
  rcases le_or_gt p 0 with hp0 | hp0
  · exact hp0.trans (by positivity)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  apply p_le_of_t hnpos hp0
  by_contra hcon
  push Not at hcon
  set t := Real.logb 2 (1 / p) / n with ht
  have hδ : delta n p ≤ 1 / 2 := delta_le_half hnpos (by linarith)
  rcases hR.lt_or_eq with hR0 | hR0
  · -- positive rate
    set ε := err / 4 with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by rw [hε]; linarith
    obtain ⟨⟨e, hg, hμ, hfix, hset⟩, h2⟩ :=
      proposition_7_1 hn g μ piN R p ε hR hcost hp hp0 hε0 hε1 hδ
    have hp1 : p ≤ 1 := hset.2.2.1
    have ht0 : 0 ≤ t := t_nonneg hnpos hp0 hp1
    have hC := h2 e hg hμ hfix hset
    simp only [] at hC
    obtain ⟨hCb, hCle, hClt⟩ := hC
    simp only [hE, hLo, hLi] at hCle hClt hCb
    have hδ0 : 0 ≤ delta n p := Real.sqrt_nonneg _
    have hneg := neg_logb_ge hε0 hε1
    have hnegpos : 0 < -Real.logb 2 (1 - ε) := lt_of_lt_of_le (div_pos hε0 log_two_pos') hneg
    have hc0 : 0 ≤ 2 + L / (-Real.logb 2 (1 - ε)) := by positivity
    have hcle : 2 + L / (-Real.logb 2 (1 - ε)) ≤ 5 * L / err :=
      coeff_le herrpos herr1 hLout (by norm_num) (by norm_num) hε hε1
    have hat : (2 + L / (-Real.logb 2 (1 - ε))) * Real.logb 2 (1 / p) / n =
        (2 + L / (-Real.logb 2 (1 - ε))) * t := by rw [ht]; ring
    rw [hat] at hCb hClt
    have hh0 : 0 ≤ WildeQIT.binaryEntropy (delta n p) := by
      unfold WildeQIT.binaryEntropy
      have := Real.binEntropy_nonneg hδ0 (by linarith)
      have h' : Real.binEntropy (delta n p) / Real.log 2 =
          -(delta n p * Real.logb 2 (delta n p)) -
            (1 - delta n p) * Real.logb 2 (1 - delta n p) := by
        unfold Real.binEntropy Real.logb; rw [Real.log_inv, Real.log_inv]; ring
      rw [← h']; exact div_nonneg this log_two_pos'.le
    have hmain := err_from_71 (b := 2 * Lin * delta n p + 4 * WildeQIT.binaryEntropy (delta n p))
      hR0 (by positivity) (by positivity) (by linarith) hCle hClt
    have hm1 : κ ≤ 1 / 2 ^ 28 * (err ^ 3 / L) := by
      rw [hexpR hR0, two_zpow]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have hm2 : κ ≤ 1 / 2 ^ 28 * (err ^ 4 * R ^ 2 / (1 + Lin) ^ 4) := by
      rw [hexpR hR0, two_zpow]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    exact pos_case herrpos herr1 hR0 hLout hLin ht0 (by linarith) (by linarith) hδ0
      (delta_le_sqrt hnpos ht0) (binEnt_le hδ0 (by linarith)) hh0 hcle hc0 hmain
  · -- zero rate
    subst hR0
    set ε := η / 3 with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by rw [hε]; linarith
    obtain ⟨⟨e, hg, hμ, hfix, hset⟩, h2⟩ :=
      proposition_7_1 hn g μ piN 0 p ε hR hcost hp hp0 hε0 hε1 hδ
    have hp1 : p ≤ 1 := hset.2.2.1
    have ht0 : 0 ≤ t := t_nonneg hnpos hp0 hp1
    have hC := h2 e hg hμ hfix hset
    simp only [] at hC
    obtain ⟨-, hCle, hClt⟩ := hC
    simp only [h72zero, hG, hLo] at hCle hClt
    have hneg := neg_logb_ge hε0 hε1
    have hnegpos : 0 < -Real.logb 2 (1 - ε) := lt_of_lt_of_le (div_pos hε0 log_two_pos') hneg
    have hc0 : 0 ≤ 2 + L / (-Real.logb 2 (1 - ε)) := by positivity
    have hcle : 2 + L / (-Real.logb 2 (1 - ε)) ≤ 5 * L / η :=
      coeff_le hgappos hgap1 hLout (by norm_num) (by norm_num) hε hε1
    have hat : (2 + L / (-Real.logb 2 (1 - ε))) * Real.logb 2 (1 / p) / n =
        (2 + L / (-Real.logb 2 (1 - ε))) * t := by rw [ht]; ring
    rw [hat] at hClt
    have hmain : η ≤ η / 3 + delta n p +
        2 * Real.sqrt (Real.log 2 * ((2 + L / (-Real.logb 2 (1 - ε))) * t)) := by
      have hx : 0 ≤ 2 * Real.sqrt (Real.log 2 * ((2 + L / (-Real.logb 2 (1 - ε))) * t)) := by
        positivity
      rcases le_or_gt ((e.simulation hn).info μ) 0 with hC0 | hC0
      · have := hCle hC0; linarith
      · have := hClt hC0
        simp only [zero_div, sub_zero, mul_one, zero_add] at this
        linarith
    have hm : κ ≤ η ^ 3 / (128 * L) := (hexp0 rfl).le
    exact zero_case hgappos hgap1 hLout ht0 (by linarith) (delta_le_sqrt hnpos ht0) hcle hc0 hmain
