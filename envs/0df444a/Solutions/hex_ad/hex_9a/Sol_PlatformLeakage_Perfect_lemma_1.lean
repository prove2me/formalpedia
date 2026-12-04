-- Prove2me | solution 1 for PlatformLeakage.Perfect.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-03T12:44:22.538402+00:00
-- url     : https://prove2.me/submissions/b5f204d5-bde3-4faf-96f0-e87ec456f1a4

import Mathlib
import Definitions.hex_03.hex_de.Def_PlatformLeakage_Perfect_Model

open PlatformLeakage PlatformLeakage.Perfect

/-- Lemma 1 (p. 15): for fees `q ≥ 0`, the closed forms (16) and (17) are the unique solutions of the
customers' equilibrium conditions (5), on the platform for every queue size `C` and off the platform. -/

-- riskiest
lemma demP_join (P : Params) (hP : P.Std) (j : PType) (C : ℕ) (q lam : ℝ)
    (hC : 1 ≤ C) (hq : q < P.v j) (_hl : 0 ≤ lam) (hm : lam < P.mu) :
    P.v j - q - P.c * Wp P C lam = 0 → lam = demandP P j C q := by
  intro heq
  obtain ⟨_, _, hmu, hc, hcs, _, _⟩ := hP
  have hphi : 0 < P.phi := by unfold Params.phi; linarith
  set A := P.v j - q with hA
  have hApos : 0 < A := sub_pos_of_lt hq
  have hmpos : 0 < P.mu - lam := sub_pos_of_lt hm
  have hCpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXne : (C : ℝ) * (P.mu - lam) ≠ 0 := mul_ne_zero hCpos.ne' hmpos.ne'
  have hmax : max (P.v j - q) 0 = P.v j - q := max_eq_left hApos.le
  -- A = P.c * Wp P C lam, with the denominator cleared
  have heq1 : A * (C : ℝ) * (P.mu - lam) = P.c * lam * P.phi := by
    have htmp : A = P.c * Wp P C lam := sub_eq_zero.mp heq
    rw [Wp] at htmp
    field_simp [hXne] at htmp
    exact htmp
  -- lam * (P.c * P.phi + (C:ℝ)*A) = P.mu * (C:ℝ)*A
  have h1 : lam * (P.c * P.phi + (C : ℝ) * A) = P.mu * ((C : ℝ) * A) := by
    nlinarith [heq1]
  have hdpos : 0 < P.c * P.phi + (C : ℝ) * A := by positivity
  have hdne : (P.c * P.phi + (C : ℝ) * A) ≠ 0 := hdpos.ne'
  have h2 : lam = (P.mu * ((C : ℝ) * A)) / (P.c * P.phi + (C : ℝ) * A) := by
    field_simp [hdne]
    nlinarith [h1]
  unfold demandP
  rw [hmax, h2]
  ring

lemma demP_pos (P : Params) (hP : P.Std) (j : PType) (C : ℕ) (q : ℝ)
    (hC : 1 ≤ C) (hq : q < P.v j) :
    0 ≤ demandP P j C q ∧ demandP P j C q < P.mu ∧ P.v j - q - P.c * Wp P C (demandP P j C q) = 0 := by
  obtain ⟨_, _, hmu, hc, hcs, _, _⟩ := hP
  have hphi : 0 < P.phi := by unfold Params.phi; linarith
  set A := P.v j - q with hA
  have hApos : 0 < A := sub_pos_of_lt hq
  have hCpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax : max (P.v j - q) 0 = P.v j - q := max_eq_left hApos.le
  unfold demandP
  rw [hmax]
  set t := (C : ℝ) * A / (P.c * P.phi + (C : ℝ) * A) with ht
  have hden : 0 < P.c * P.phi + (C : ℝ) * A := by positivity
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos (mul_pos hCpos hApos) hden
  have ht1 : t < 1 := by
    rw [ht]
    apply (div_lt_one hden).mpr
    have : 0 < P.c * P.phi := mul_pos hc hphi
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    exact mul_nonneg (le_of_lt hmu) (le_of_lt ht0)
  · rw [ht]
    simpa using mul_lt_mul_of_pos_left ht1 hmu
  · subst A
    set d := P.c * P.phi + (C : ℝ) * (P.v j - q) with hd
    have hdpos : 0 < d := by positivity
    set x := (C : ℝ) * (P.v j - q) / d with hx
    have hxl : x < 1 := by
      rw [hx]
      apply (div_lt_one hdpos).mpr
      have : 0 < P.c * P.phi := mul_pos hc hphi
      nlinarith
    have hxlt : P.mu * x < P.mu := by nlinarith [hxl]
    have hmu2 : 0 < P.mu - P.mu * x := by nlinarith
    set A' := P.v j - q with hA'
    have hAeq : (C : ℝ) * A' * (1 - x) = P.c * P.phi * x := by
      rw [hx]
      field_simp [hd]
      ring
    have hE : P.c * ((P.mu * x) / ((C : ℝ) * (P.mu - P.mu * x)) * P.phi) = A' := by
      rw [hx]
      field_simp [hd]
      ring
    have hdem : demandP P j C q = P.mu * x := by
      unfold demandP
      rw [hmax, hx, hd]
    unfold Wp
    rw [ht, ←hE]
    ring

lemma demP_zero (P : Params) (j : PType) (C : ℕ) (q : ℝ) (hC : C = 0 ∨ q ≥ P.v j) :
    demandP P j C q = 0 := by
  rcases hC with hC0 | hq
  · rw [hC0]
    unfold demandP
    simp [zero_mul, mul_zero, add_zero, zero_div]
  · have hmq : P.v j - q ≤ 0 := by linarith
    unfold demandP
    simp [max_eq_right hmq, mul_zero, add_zero, zero_div]

lemma demO_join (P : Params) (hP : P.Std) (j : PType) (q lam : ℝ)
    (hq : q + P.Ro < P.v j) (_hl : 0 ≤ lam) (hm : lam < P.mu) :
    P.v j - q - P.c * Wo P lam - P.Ro = 0 → lam = demandO P j q := by
  intro heq
  obtain ⟨_, _, hmu, hc, hcs, _, _⟩ := hP
  have hphi : 0 < P.phi := by unfold Params.phi; linarith
  set A := P.v j - q - P.Ro with hA
  have hApos : 0 < A := by linarith
  have hmpos : 0 < P.mu - lam := sub_pos_of_lt hm
  have hXne : (P.mu - lam) ≠ 0 := hmpos.ne'
  have hmax : max (P.v j - q - P.Ro) 0 = P.v j - q - P.Ro := max_eq_left hApos.le
  -- A = P.c * Wo P lam, denominator cleared
  have heq1 : A * (P.mu - lam) = P.c * lam * P.phi := by
    have htmp : A = P.c * Wo P lam := by linarith
    rw [Wo] at htmp
    field_simp [hXne] at htmp
    exact htmp
  -- lam * (P.c * P.phi + A) = P.mu * A
  have h1 : lam * (P.c * P.phi + A) = P.mu * A := by
    nlinarith [heq1]
  set d := P.c * P.phi + A with hd
  have hdpos : 0 < d := by positivity
  have hdne : d ≠ 0 := hdpos.ne'
  have h2 : lam = (P.mu * A) / (P.c * P.phi + A) := by
    field_simp [hdne]
    nlinarith [h1]
  unfold demandO
  rw [hmax, h2]
  ring

lemma demO_pos (P : Params) (hP : P.Std) (j : PType) (q : ℝ) (hq : q + P.Ro < P.v j) :
    0 ≤ demandO P j q ∧ demandO P j q < P.mu ∧ P.v j - q - P.c * Wo P (demandO P j q) - P.Ro = 0 := by
  obtain ⟨_, _, hmu, hc, hcs, _, _⟩ := hP
  have hphi : 0 < P.phi := by unfold Params.phi; linarith
  set A := P.v j - q - P.Ro with hA
  have hApos : 0 < A := by linarith
  have hmax : max (P.v j - q - P.Ro) 0 = P.v j - q - P.Ro := max_eq_left hApos.le
  unfold demandO
  rw [hmax]
  set t := (P.v j - q - P.Ro) / (P.c * P.phi + (P.v j - q - P.Ro)) with ht
  have hden : 0 < P.c * P.phi + (P.v j - q - P.Ro) :=
    add_pos (mul_pos hc hphi) hApos
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos hApos hden
  have ht1 : t < 1 := by
    rw [ht]
    apply (div_lt_one hden).mpr
    have : 0 < P.c * P.phi := mul_pos hc hphi
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    exact mul_nonneg (le_of_lt hmu) (le_of_lt ht0)
  · rw [ht]
    simpa using mul_lt_mul_of_pos_left ht1 hmu
  · subst A
    set d := P.c * P.phi + (P.v j - q - P.Ro) with hd
    have hdpos : 0 < d := by positivity
    set x := (P.v j - q - P.Ro) / d with hx
    have hxl : x < 1 := by
      rw [hx]
      apply (div_lt_one hdpos).mpr
      have : 0 < P.c * P.phi := mul_pos hc hphi
      nlinarith
    have hxlt : P.mu * x < P.mu := by nlinarith [hxl]
    have hmu2 : 0 < P.mu - P.mu * x := by nlinarith
    set A' := P.v j - q - P.Ro with hA'
    have hAeq : A' * (1 - x) = P.c * P.phi * x := by
      rw [hx]
      field_simp [hd]
      ring
    have hE : P.c * ((P.mu * x) / (P.mu - P.mu * x) * P.phi) = A' := by
      rw [hx]
      field_simp [hd]
      ring
    have hdem : demandO P j q = P.mu * x := by
      unfold demandO
      rw [hmax, hx, hd]
    unfold Wo
    rw [ht, hE]
    ring

lemma demO_zero (P : Params) (j : PType) (q : ℝ) (hq : P.v j ≤ q + P.Ro) :
    demandO P j q = 0 := by
  have hA : P.v j - q - P.Ro ≤ 0 := by linarith
  unfold demandO
  simp [max_eq_right hA]

theorem solution (P : Params) (hP : P.Std) (j : PType) :
    (∀ (C : ℕ) (q lam : ℝ), 0 ≤ q → (IsEqDemandP P j C q lam ↔ lam = demandP P j C q)) ∧
    (∀ q lam : ℝ, 0 ≤ q → (IsEqDemandO P j q lam ↔ lam = demandO P j q)) := by
  constructor
  · intro C q lam _
    unfold IsEqDemandP
    split_ifs with h
    · refine ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨hl, hm, heq⟩ := h'
        exact demP_join P hP j C q lam h.1 h.2 hl hm heq
      · rw [h']
        exact demP_pos P hP j C q h.1 h.2
    · have h2 : C = 0 ∨ q ≥ P.v j := by
        by_contra h3
        have hC0 : C ≠ 0 := not_or.mp h3 |>.1
        have hq : q < P.v j := not_le.mp (not_or.mp h3).2
        exact h ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero hC0), hq⟩
      rw [demP_zero P j C q h2]
  · intro q lam _
    unfold IsEqDemandO
    split_ifs with h
    · refine ⟨fun h' => ?_, fun h' => ?_⟩
      · obtain ⟨hl, hm, heq⟩ := h'
        exact demO_join P hP j q lam h hl hm heq
      · rw [h']
        exact demO_pos P hP j q h
    · have h2 : P.v j ≤ q + P.Ro := not_lt.mp h
      rw [demO_zero P j q h2]
