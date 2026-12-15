-- Prove2me | solution 1 for HZFixp.Main.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:17:36.741102+00:00
-- url     : https://prove2.me/submissions/1dd4552e-f0d4-4d37-b1bb-8273d1b30e37

import Mathlib
import Definitions.hex_92.hex_67.Def_HZFixp_Main_ReciprocalVI
import Definitions.hex_ca.hex_e3.Def_HZFixp_Main_Gates

open HZFixp.Main

private lemma G_le {x y Q : ℝ} (hxy : 0 < x + y) (hQ : 0 < Q) (h : 1 / (x + y) - Q ≤ 0) :
    1 / Q - y ≤ x := by
  have : 1 / Q ≤ x + y := by
    rw [one_div_le hQ hxy]; linarith
  linarith

private lemma G_ge {x y Q : ℝ} (hxy : 0 < x + y) (hQ : 0 < Q) (h : 0 ≤ 1 / (x + y) - Q) :
    x ≤ 1 / Q - y := by
  have : x + y ≤ 1 / Q := by
    rw [le_one_div hxy hQ]; linarith
  linarith

private lemma G_eq {x y Q : ℝ} (hxy : 0 < x + y) (hQ : 0 < Q) (h : 1 / (x + y) - Q = 0) :
    x = 1 / Q - y :=
  le_antisymm (G_ge hxy hQ h.ge) (G_le hxy hQ h.le)

private lemma core_pos (μ x y T lo hi Qy QT : ℝ) (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y)
    (hT : 0 < T) (hloT : lo < T) (hThi : T < hi) (hQy : 0 < Qy)
    (hbox : BoxCond lo hi y (μ * gateGy 1 x y Qy)) (hQT : y = T → Qy = QT)
    (hlt : y < T → 1 / QT - T < 1 / Qy - y) (hgt : T < y → 1 / Qy - y < 1 / QT - T) :
    SignType.sign (μ * gateH 1 x y T) = -SignType.sign (x - gateXStar QT T) ∧
      (μ * gateH 1 x y T = 0 ↔ y = T) ∧ (y = T ↔ x = gateXStar QT T) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbox
  have hxy : 0 < x + y := by linarith
  have hxT : 0 < x + T := by linarith
  simp only [gateGy, gateK, one_mul] at h3 h4 h5
  simp only [gateH, gateB, gateK, gateXStar, one_mul]
  have fa : y < T → 1 / QT - T < x := by
    intro h
    have : 1 / Qy - y ≤ x := by
      rcases h1.eq_or_lt with e | e
      · have := h3 e.symm
        exact G_le hxy hQy (by nlinarith)
      · have := h4 e (by linarith)
        have : 1 / (x + y) - Qy = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · exact h'
        exact (G_eq hxy hQy this).ge
    linarith [hlt h]
  have fc : T < y → x < 1 / QT - T := by
    intro h
    have : x ≤ 1 / Qy - y := by
      rcases h2.eq_or_lt with e | e
      · have := h5 e
        exact G_ge hxy hQy (by nlinarith)
      · have := h4 (by linarith) e
        have : 1 / (x + y) - Qy = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · exact h'
        exact (G_eq hxy hQy this).le
    linarith [hgt h]
  have fb : y = T → x = 1 / QT - T := by
    intro h
    have := h4 (by linarith) (by linarith)
    have : 1 / (x + y) - Qy = 0 := by
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · exact h'
    have := G_eq hxy hQy this
    rw [hQT h, h] at this
    exact this
  rcases lt_trichotomy y T with h | h | h
  · have hh : 1 / (x + T) - 1 / (x + y) < 0 := by
      have : 1 / (x + T) < 1 / (x + y) := one_div_lt_one_div_of_lt hxy (by linarith)
      linarith
    have hm : μ * (1 / (x + T) - 1 / (x + y)) < 0 := mul_neg_of_pos_of_neg hμ hh
    have := fa h
    refine ⟨?_, ?_, ?_⟩
    · rw [sign_neg hm, sign_pos (by linarith)] <;> rfl
    · exact ⟨fun e => absurd e hm.ne, fun e => absurd e h.ne⟩
    · exact ⟨fun e => absurd e h.ne, fun e => by linarith⟩
  · have := fb h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · simp [this]
    · simp
    · simp [this]
  · have hh : 0 < 1 / (x + T) - 1 / (x + y) := by
      have : 1 / (x + y) < 1 / (x + T) := one_div_lt_one_div_of_lt hxT (by linarith)
      linarith
    have hm : 0 < μ * (1 / (x + T) - 1 / (x + y)) := mul_pos hμ hh
    have := fc h
    refine ⟨?_, ?_, ?_⟩
    · rw [sign_pos hm, sign_neg (by linarith)] <;> rfl
    · exact ⟨fun e => absurd e hm.ne', fun e => absurd e h.ne'⟩
    · exact ⟨fun e => absurd e h.ne', fun e => by linarith⟩

private lemma core_neg (μ x y T lo hi Qy QT : ℝ) (hμ : 0 < μ) (hx : 0 < x) (hy : 0 < y)
    (hT : 0 < T) (hloT : lo < T) (hThi : T < hi) (hQy : 0 < Qy)
    (hbox : BoxCond lo hi y (μ * gateGy (-1) x y Qy)) (hQT : y = T → Qy = QT)
    (hlt : y < T → 1 / Qy - y < 1 / QT - T) (hgt : T < y → 1 / QT - T < 1 / Qy - y) :
    SignType.sign (μ * gateH (-1) x y T) = -SignType.sign (x - gateXStar QT T) ∧
      (μ * gateH (-1) x y T = 0 ↔ y = T) ∧ (y = T ↔ x = gateXStar QT T) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbox
  have hxy : 0 < x + y := by linarith
  have hxT : 0 < x + T := by linarith
  simp only [gateGy, gateK] at h3 h4 h5
  simp only [gateH, gateB, gateK, gateXStar]
  have fa : y < T → x < 1 / QT - T := by
    intro h
    have : x ≤ 1 / Qy - y := by
      rcases h1.eq_or_lt with e | e
      · have := h3 e.symm
        exact G_ge hxy hQy (by nlinarith)
      · have := h4 e (by linarith)
        have : 1 / (x + y) - Qy = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · linarith
        exact (G_eq hxy hQy this).le
    linarith [hlt h]
  have fc : T < y → 1 / QT - T < x := by
    intro h
    have : 1 / Qy - y ≤ x := by
      rcases h2.eq_or_lt with e | e
      · have := h5 e
        exact G_le hxy hQy (by nlinarith)
      · have := h4 (by linarith) e
        have : 1 / (x + y) - Qy = 0 := by
          rcases mul_eq_zero.1 this with h' | h'
          · linarith
          · linarith
        exact (G_eq hxy hQy this).ge
    linarith [hgt h]
  have fb : y = T → x = 1 / QT - T := by
    intro h
    have := h4 (by linarith) (by linarith)
    have : 1 / (x + y) - Qy = 0 := by
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    have := G_eq hxy hQy this
    rw [hQT h, h] at this
    exact this
  rcases lt_trichotomy y T with h | h | h
  · have hh : 0 < -1 * (1 / (x + T) - 1 / (x + y)) := by
      have : 1 / (x + T) < 1 / (x + y) := one_div_lt_one_div_of_lt hxy (by linarith)
      linarith
    have hm : 0 < μ * (-1 * (1 / (x + T) - 1 / (x + y))) := mul_pos hμ hh
    have := fa h
    refine ⟨?_, ?_, ?_⟩
    · rw [sign_pos hm, sign_neg (by linarith)] <;> rfl
    · exact ⟨fun e => absurd e hm.ne', fun e => absurd e h.ne⟩
    · exact ⟨fun e => absurd e h.ne, fun e => by linarith⟩
  · have := fb h
    subst h
    refine ⟨?_, ?_, ?_⟩
    · simp [this]
    · simp
    · simp [this]
  · have hh : -1 * (1 / (x + T) - 1 / (x + y)) < 0 := by
      have : 1 / (x + y) < 1 / (x + T) := one_div_lt_one_div_of_lt hxT (by linarith)
      linarith
    have hm : μ * (-1 * (1 / (x + T) - 1 / (x + y))) < 0 := mul_neg_of_pos_of_neg hμ hh
    have := fc h
    refine ⟨?_, ?_, ?_⟩
    · rw [sign_neg hm, sign_pos (by linarith)] <;> rfl
    · exact ⟨fun e => absurd e hm.ne, fun e => absurd e h.ne'⟩
    · exact ⟨fun e => absurd e h.ne', fun e => by linarith⟩

/-- closed form of the harmonic `f`. -/
private lemma harm_form (ρ y A B : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hy : 0 < y) (hA : 0 < A)
    (hB : 0 < B) :
    1 / harmQ ρ y A B - y
      = (y * (ρ * A + (1 - ρ) * B) + A * B) / (y + (ρ * B + (1 - ρ) * A)) := by
  have h1 : 0 < y + A := by linarith
  have h2 : 0 < y + B := by linarith
  have h3 : 0 < y + (ρ * B + (1 - ρ) * A) := by nlinarith
  have hQ : harmQ ρ y A B = (y + (ρ * B + (1 - ρ) * A)) / ((y + A) * (y + B)) := by
    unfold harmQ; field_simp; ring
  rw [hQ, one_div_div, eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']
  ring

private lemma harm_mono (ρ A B y₁ y₂ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hy₁ : 0 < y₁)
    (h12 : y₁ < y₂) (hA : 0 < A) (hAB : A < B) :
    1 / harmQ ρ y₁ A B - y₁ < 1 / harmQ ρ y₂ A B - y₂ := by
  have hB : 0 < B := by linarith
  rw [harm_form ρ y₁ A B hρ hρ1 hy₁ hA hB, harm_form ρ y₂ A B hρ hρ1 (by linarith) hA hB]
  have h3 : 0 < y₁ + (ρ * B + (1 - ρ) * A) := by nlinarith
  have h4 : 0 < y₂ + (ρ * B + (1 - ρ) * A) := by nlinarith
  rw [div_lt_div_iff₀ h3 h4]
  have hk : 0 < ρ * (1 - ρ) * (B - A) ^ 2 :=
    mul_pos (mul_pos hρ (by linarith)) (pow_pos (by linarith) 2)
  nlinarith [mul_pos (sub_pos.2 h12) hk]

private lemma harm_pos (ρ y A B : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hy : 0 < y) (hA : 0 < A)
    (hB : 0 < B) : 0 < harmQ ρ y A B := by
  unfold harmQ
  have : 0 < 1 - ρ := by linarith
  positivity

/-- strict antitonicity of the reciprocal `f` on `[0.999T, 1.001T]`. -/
private lemma rec_facts (κ c β T A : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hA : 0 < A)
    (hT : 0 < T) (hβ : |β| ≤ T / 20) (hκs : κ ≤ T / 20 * (A + c)) :
    (∀ y, 0.999 * T ≤ y → y ≤ 1.001 * T → 0.94 / (T + β) ≤ recQ κ c β T y A) ∧
    (∀ y₁ y₂, 0.999 * T ≤ y₁ → y₁ < y₂ → y₂ ≤ 1.001 * T →
      recQ κ c β T y₁ A - recQ κ c β T y₂ A ≤ (y₂ - y₁) * (0.01 / ((T + β) * T))) := by
  have hβ' := abs_le.1 hβ
  have hR : 0 < T + β := by linarith [hβ'.1]
  have hRl : 0.95 * T ≤ T + β := by linarith [hβ'.1]
  have hD : 0 < recD κ c β T := by unfold recD; positivity
  have hDT : 0 < recD κ c β T / T := div_pos hD hT
  have hRA : 0 < (T + β) * A := mul_pos hR hA
  refine ⟨?_, ?_⟩
  · intro y hy1 hy2
    have hy : 0 < y := by linarith
    have hE : 0 < recD κ c β T / T * y + (T + β) * A := by positivity
    have hElb : 19.98 * κ ≤ recD κ c β T / T * y + (T + β) * A := by
      have e1 : recD κ c β T * 0.999 ≤ recD κ c β T / T * y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hT]
        nlinarith
      have e2 : 19 * κ ≤ (T + β) * (A + c) := by
        have : 0 < A + c := by linarith
        nlinarith
      unfold recD at e1 ⊢
      nlinarith [mul_nonneg hR.le hc]
    unfold recQ
    have t1 : 0.9999 / (T + β) ≤ 101 * T / (T + β) / (y + 100 * T) := by
      rw [div_div, div_le_div_iff₀ hR (by positivity)]
      nlinarith
    have t2 : κ / (T + β) / (recD κ c β T / T * y + (T + β) * A) ≤ 0.0501 / (T + β) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hR]
      nlinarith
    have : 0.94 / (T + β) = 0.9999 / (T + β) - 0.0599 / (T + β) := by ring
    have t3 : 0.0501 / (T + β) ≤ 0.0599 / (T + β) := by
      apply div_le_div_of_nonneg_right _ hR.le; norm_num
    linarith
  · intro y₁ y₂ hy1 h12 hy2
    have hy₁ : 0 < y₁ := by linarith
    have hy₂ : 0 < y₂ := by linarith
    have hE1 : 0 < recD κ c β T / T * y₁ + (T + β) * A := by positivity
    have hE2 : 0 < recD κ c β T / T * y₂ + (T + β) * A := by positivity
    have hP1 : 0 < y₁ + 100 * T := by positivity
    have hP2 : 0 < y₂ + 100 * T := by positivity
    unfold recQ
    have n : κ / (T + β) / (recD κ c β T / T * y₂ + (T + β) * A)
        ≤ κ / (T + β) / (recD κ c β T / T * y₁ + (T + β) * A) := by
      apply div_le_div_of_nonneg_left (by positivity) hE1
      nlinarith
    have p : 101 * T / (T + β) / (y₁ + 100 * T) - 101 * T / (T + β) / (y₂ + 100 * T)
        ≤ (y₂ - y₁) * (0.01 / ((T + β) * T)) := by
      have e : (y₂ - y₁) * (0.01 / ((T + β) * T))
          - (101 * T / (T + β) / (y₁ + 100 * T) - 101 * T / (T + β) / (y₂ + 100 * T))
          = (y₂ - y₁) * (0.01 * ((y₁ + 100 * T) * (y₂ + 100 * T)) - 101 * T ^ 2)
            / ((T + β) * T * (y₁ + 100 * T) * (y₂ + 100 * T)) := by
        field_simp
        ring
      have : 0 ≤ (y₂ - y₁) * (0.01 * ((y₁ + 100 * T) * (y₂ + 100 * T)) - 101 * T ^ 2)
            / ((T + β) * T * (y₁ + 100 * T) * (y₂ + 100 * T)) := by
        apply div_nonneg _ (by positivity)
        apply mul_nonneg (by linarith)
        have a1 : 100.999 * T ≤ y₁ + 100 * T := by linarith
        have a2 : 100.999 * T ≤ y₂ + 100 * T := by linarith
        have : (100.999 * T) * (100.999 * T) ≤ (y₁ + 100 * T) * (y₂ + 100 * T) :=
          mul_le_mul a1 a2 (by positivity) hP1.le
        nlinarith [sq_nonneg T]
      linarith
    linarith

private lemma rec_mono (κ c β T A y₁ y₂ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hA : 0 < A)
    (hT : 0 < T) (hβ : |β| ≤ T / 20) (hκs : κ ≤ T / 20 * (A + c))
    (hy1 : 0.999 * T ≤ y₁) (h12 : y₁ < y₂) (hy2 : y₂ ≤ 1.001 * T) :
    1 / recQ κ c β T y₂ A - y₂ < 1 / recQ κ c β T y₁ A - y₁ := by
  obtain ⟨hlb, hdf⟩ := rec_facts κ c β T A hκ hc hA hT hβ hκs
  have hβ' := abs_le.1 hβ
  have hR : 0 < T + β := by linarith [hβ'.1]
  have hq0 : 0 < 0.94 / (T + β) := by positivity
  have l1 := hlb y₁ hy1 (by linarith)
  have l2 := hlb y₂ (by linarith) hy2
  have hQ1 : 0 < recQ κ c β T y₁ A := by linarith
  have hQ2 : 0 < recQ κ c β T y₂ A := by linarith
  have d := hdf y₁ y₂ hy1 h12 hy2
  set Q1 := recQ κ c β T y₁ A
  set Q2 := recQ κ c β T y₂ A
  have hprod : 0.01 / ((T + β) * T) < Q1 * Q2 := by
    have : 0.94 / (T + β) * (0.94 / (T + β)) ≤ Q1 * Q2 := mul_le_mul l1 l2 hq0.le hQ1.le
    have : 0.01 / ((T + β) * T) < 0.94 / (T + β) * (0.94 / (T + β)) := by
      rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hR hT, mul_pos hR hR]
    linarith
  have e : 1 / Q1 - 1 / Q2 = (Q2 - Q1) / (Q1 * Q2) := by field_simp
  have : (Q1 - Q2) / (Q1 * Q2) < y₂ - y₁ := by
    rw [div_lt_iff₀ (mul_pos hQ1 hQ2)]
    nlinarith [mul_lt_mul_of_pos_left hprod (sub_pos.2 h12)]
  have e2 : (Q2 - Q1) / (Q1 * Q2) = -((Q1 - Q2) / (Q1 * Q2)) := by ring
  linarith

theorem solution :
    (∀ (μ ρ a₁ b₁ a₂ b₂ ℓ u A B x y : ℝ), 0 < μ → 0 < ρ → ρ < 1 → 0 < a₁ → a₁ < b₁ → b₁ < a₂ →
      a₂ < b₂ → 0 < ℓ → ℓ ≤ harmH ρ a₁ a₂ → harmH ρ b₁ b₂ ≤ u →
      A ∈ Set.Icc a₁ b₁ → B ∈ Set.Icc a₂ b₂ → x ∈ Set.Icc ℓ u →
      BoxCond 0.999 1.001 y (μ * gateGy (-1) x y (harmQ ρ y A B)) →
      SignType.sign (μ * gateH (-1) x y 1) =
          -SignType.sign (x - gateXStar (harmQ ρ 1 A B) 1) ∧
        (μ * gateH (-1) x y 1 = 0 ↔ y = 1) ∧ (y = 1 ↔ x = gateXStar (harmQ ρ 1 A B) 1)) ∧
    (∀ (μ κ c β a b ℓ u : ℝ) (T : ℕ) (A x y : ℝ), 0 < μ → 0 < κ → 0 ≤ c → 0 < a → a ≤ b →
      0 < ℓ → ℓ ≤ recJ κ c β b → recJ κ c β a ≤ u → 1 ≤ T → 20 * (u + |β|) ≤ (T : ℝ) →
      A ∈ Set.Icc a b → x ∈ Set.Icc ℓ u →
      BoxCond (0.999 * T) (1.001 * T) y (μ * gateGy 1 x y (recQ κ c β T y A)) →
      SignType.sign (μ * gateH 1 x y T) =
          -SignType.sign (x - gateXStar (recQ κ c β T T A) T) ∧
        (μ * gateH 1 x y T = 0 ↔ y = T) ∧ (y = T ↔ x = gateXStar (recQ κ c β T T A) T)) ∧
    (∀ (μ β Y x y : ℝ), 0 < μ → 2 ≤ β → 0 < Y → x ∈ Set.Icc (1 : ℝ) 2 →
      BoxCond (0.999 * (2 * β)) (1.001 * (2 * β)) y (μ * gateGy 1 x y (fbQ β y Y)) →
      SignType.sign (μ * gateH 1 x y (2 * β)) =
          -SignType.sign (x - gateXStar (fbQ β (2 * β) Y) (2 * β)) ∧
        (μ * gateH 1 x y (2 * β) = 0 ↔ y = 2 * β) ∧
        (y = 2 * β ↔ x = gateXStar (fbQ β (2 * β) Y) (2 * β))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ ρ a₁ b₁ a₂ b₂ ℓ u A B x y hμ hρ hρ1 ha₁ hab₁ hba hab₂ hℓ _ _ hA hB hx hbox
    have hy : 0 < y := by linarith [hbox.1]
    have hA0 : 0 < A := by linarith [hA.1]
    have hAB : A < B := by linarith [hA.2, hB.1]
    exact core_neg μ x y 1 0.999 1.001 _ _ hμ (by linarith [hx.1]) hy one_pos (by norm_num)
      (by norm_num) (harm_pos ρ y A B hρ hρ1 hy hA0 (by linarith)) hbox (fun h => by rw [h])
      (fun h => harm_mono ρ A B y 1 hρ hρ1 hy h hA0 hAB)
      (fun h => harm_mono ρ A B 1 y hρ hρ1 one_pos h hA0 hAB)
  · intro μ κ c β a b ℓ u T A x y hμ hκ hc ha hab hℓ _ hJu hT1 hTu hA hx hbox
    have hT : (0 : ℝ) < T := by exact_mod_cast hT1
    have hu : 0 < u := by linarith [hx.1, hx.2]
    have hβ : |β| ≤ (T : ℝ) / 20 := by linarith
    have hA0 : 0 < A := by linarith [hA.1]
    have hy1 : 0.999 * (T : ℝ) ≤ y := hbox.1
    have hy2 : y ≤ 1.001 * (T : ℝ) := hbox.2.1
    have hy : 0 < y := by nlinarith
    have hκs : κ ≤ (T : ℝ) / 20 * (A + c) := by
      have hac : 0 < a + c := by linarith
      have h1 : κ / (a + c) ≤ (T : ℝ) / 20 := by
        unfold recJ at hJu
        have := neg_abs_le β
        linarith
      rw [div_le_iff₀ hac] at h1
      have : (T : ℝ) / 20 * (a + c) ≤ (T : ℝ) / 20 * (A + c) :=
        mul_le_mul_of_nonneg_left (by linarith [hA.1]) (by positivity)
      linarith
    have hQpos : 0 < recQ κ c β T y A := by
      have := (rec_facts κ c β T A hκ hc hA0 hT hβ hκs).1 y hy1 hy2
      have hR : 0 < (T : ℝ) + β := by linarith [(abs_le.1 hβ).1]
      have : 0 < 0.94 / ((T : ℝ) + β) := by positivity
      linarith
    exact core_pos μ x y T (0.999 * T) (1.001 * T) _ _ hμ (by linarith [hx.1]) hy hT
      (by linarith) (by linarith) hQpos hbox (fun h => by rw [h])
      (fun h => rec_mono κ c β T A y T hκ hc hA0 hT hβ hκs hy1 h (by linarith))
      (fun h => rec_mono κ c β T A T y hκ hc hA0 hT hβ hκs (by linarith) h hy2)
  · intro μ β Y x y hμ hβ hY hx hbox
    have hy1 := hbox.1
    have hy : 0 < y := by nlinarith
    have hd : 0 < fbD β := by unfold fbD; positivity
    have hd1 : fbD β < 1 := by
      unfold fbD; rw [div_lt_one (by linarith)]; linarith
    have hQ : ∀ t, 0 < t → 1 / fbQ β t Y = Y + fbD β * t := by
      intro t ht; unfold fbQ; rw [one_div_one_div]
    have hQpos : 0 < fbQ β y Y := by unfold fbQ; positivity
    have h2β : (0 : ℝ) < 2 * β := by linarith
    exact core_pos μ x y (2 * β) (0.999 * (2 * β)) (1.001 * (2 * β)) _ _ hμ (by linarith [hx.1])
      hy h2β (by linarith) (by linarith) hQpos hbox (fun h => by rw [h])
      (fun h => by rw [hQ y hy, hQ _ h2β]; nlinarith)
      (fun h => by rw [hQ y hy, hQ _ h2β]; nlinarith)
