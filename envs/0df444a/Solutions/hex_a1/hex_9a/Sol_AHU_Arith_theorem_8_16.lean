-- Prove2me | solution 1 for AHU.Arith.theorem_8_16
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:59:33.352151+00:00
-- url     : https://prove2.me/submissions/a53439f4-f55b-4c32-9a0a-c39e06dfe569

import Mathlib
import Definitions.hex_78.hex_51.Def_AHU_Arith_IsGCD
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX

namespace AHU.Arith

theorem remSucc (a₀ a₁ : ℤ) (i : ℕ) :
    remSeq a₀ a₁ (i+2) = (if remSeq a₀ a₁ (i+1) = 0 then 0 else remSeq a₀ a₁ i % remSeq a₀ a₁ (i+1)) := by
  rw [remSeq.eq_3]; split_ifs <;> rfl

theorem remSucc_of_ne (a₀ a₁ : ℤ) (i : ℕ) (h : remSeq a₀ a₁ (i+1) ≠ 0) :
    remSeq a₀ a₁ (i+2) = remSeq a₀ a₁ i % remSeq a₀ a₁ (i+1) := by
  rw [remSucc]; simp [h]

theorem remSucc_of_eq (a₀ a₁ : ℤ) (i : ℕ) (h : remSeq a₀ a₁ (i+1) = 0) :
    remSeq a₀ a₁ (i+2) = 0 := by
  rw [remSucc]; simp [h]

theorem rem_nonneg (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ) :
    0 ≤ remSeq a₀ a₁ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp only [remSeq]; omega
    | 1 => simp only [remSeq]; omega
    | (i+2) =>
      by_cases h : remSeq a₀ a₁ (i+1) = 0
      · rw [remSucc_of_eq a₀ a₁ i h]
      · rw [remSucc_of_ne a₀ a₁ i h]
        exact Int.emod_nonneg _ h

theorem rem_lt (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ)
    (h : remSeq a₀ a₁ (i+1) ≠ 0) :
    remSeq a₀ a₁ (i+2) < remSeq a₀ a₁ (i+1) := by
  rw [remSucc_of_ne a₀ a₁ i h]
  have hnn := rem_nonneg a₀ a₁ h₀ h₁ (i+1)
  exact Int.emod_lt_of_pos _ (by omega)

theorem dvd_next_of_dvd (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ) (c : ℤ)
    (hci : c ∣ remSeq a₀ a₁ i) (hci1 : c ∣ remSeq a₀ a₁ (i+1)) :
    c ∣ remSeq a₀ a₁ (i+2) := by
  by_cases h : remSeq a₀ a₁ (i+1) = 0
  · rw [remSucc_of_eq a₀ a₁ i h]; exact dvd_zero c
  · rw [remSucc_of_ne a₀ a₁ i h]
    have hdecomp := Int.mul_ediv_add_emod (remSeq a₀ a₁ i) (remSeq a₀ a₁ (i+1))
    have hgoal : remSeq a₀ a₁ i % remSeq a₀ a₁ (i+1)
        = remSeq a₀ a₁ i - remSeq a₀ a₁ (i+1) * (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) := by
      omega
    rw [hgoal]
    exact dvd_sub hci (Dvd.dvd.mul_right hci1 _)

theorem dvd_all_of_dvd01 (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (c : ℤ)
    (hc₀ : c ∣ a₀) (hc₁ : c ∣ a₁) (i : ℕ) : c ∣ remSeq a₀ a₁ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simpa only [remSeq] using hc₀
    | 1 => simpa only [remSeq] using hc₁
    | (i+2) =>
      have h1 : c ∣ remSeq a₀ a₁ i := ih i (by omega)
      have h2 : c ∣ remSeq a₀ a₁ (i+1) := ih (i+1) (by omega)
      exact dvd_next_of_dvd a₀ a₁ h₀ h₁ i c h1 h2

theorem rem_zero_succ (a₀ a₁ : ℤ) (i : ℕ) (hi : 1 ≤ i)
    (h : remSeq a₀ a₁ i = 0) : remSeq a₀ a₁ (i+1) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
  exact remSucc_of_eq a₀ a₁ t h

theorem rem_ne_of_le (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (n j : ℕ)
    (hn : remSeq a₀ a₁ n ≠ 0) (hj : j ≤ n) : remSeq a₀ a₁ j ≠ 0 := by
  intro hj0
  have hj1 : 1 ≤ j := by
    match j with
    | 0 => simp only [remSeq] at hj0; omega
    | (_+1) => omega
  have hprop : ∀ d : ℕ, remSeq a₀ a₁ (j + d) = 0 := by
    intro d
    induction d with
    | zero => simpa using hj0
    | succ d ih =>
      have h := rem_zero_succ a₀ a₁ (j + d) (by omega) ih
      rwa [show j + (d + 1) = (j + d) + 1 from by ring] 
  have := hprop (n - j)
  rw [show j + (n - j) = n from by omega] at this
  exact hn this

theorem last_dvd_prev (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (k : ℕ)
    (hk : remSeq a₀ a₁ k ≠ 0) (hk1 : remSeq a₀ a₁ (k+1) = 0) (hkpos : 1 ≤ k) :
    remSeq a₀ a₁ k ∣ remSeq a₀ a₁ (k-1) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hstep : remSeq a₀ a₁ (i+2) = remSeq a₀ a₁ i % remSeq a₀ a₁ (i+1) :=
    remSucc_of_ne a₀ a₁ i hk
  rw [hstep] at hk1
  have hdvd : remSeq a₀ a₁ (i+1) ∣ remSeq a₀ a₁ i := Int.dvd_of_emod_eq_zero hk1
  simpa using hdvd

theorem dvd_all_backward (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (n : ℕ)
    (hn : remSeq a₀ a₁ n ≠ 0)
    (hstep : remSeq a₀ a₁ n ∣ remSeq a₀ a₁ (n-1)) (j : ℕ) (hj : j ≤ n) :
    remSeq a₀ a₁ n ∣ remSeq a₀ a₁ j := by
  have aux : ∀ (d j : ℕ), j + d = n → remSeq a₀ a₁ n ∣ remSeq a₀ a₁ j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hjj
      match d with
      | 0 =>
        have : j = n := by omega
        subst this; exact dvd_refl _
      | 1 =>
        have hjn : j = n - 1 := by omega
        rw [hjn]; exact hstep
      | (d + 2) =>
        have h1 : remSeq a₀ a₁ n ∣ remSeq a₀ a₁ (j+1) :=
          ih (d+1) (by omega) (j+1) (by omega)
        have h2 : remSeq a₀ a₁ n ∣ remSeq a₀ a₁ (j+2) :=
          ih d (by omega) (j+2) (by omega)
        have hne : remSeq a₀ a₁ (j+1) ≠ 0 :=
          rem_ne_of_le a₀ a₁ h₀ h₁ n (j+1) hn (by omega)
        have hmod : remSeq a₀ a₁ (j+2) = remSeq a₀ a₁ j % remSeq a₀ a₁ (j+1) := by
          have := remSucc_of_ne a₀ a₁ j hne
          convert this using 2 <;> ring_nf
        have hdecomp : remSeq a₀ a₁ (j+1) * (remSeq a₀ a₁ j / remSeq a₀ a₁ (j+1))
            + remSeq a₀ a₁ j % remSeq a₀ a₁ (j+1) = remSeq a₀ a₁ j :=
          Int.mul_ediv_add_emod _ _
        rw [← hmod] at hdecomp
        rw [← hdecomp]
        exact dvd_add (Dvd.dvd.mul_right h1 _) h2
  exact aux (n - j) j (by omega)

theorem exists_remSeq_output (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    ∃ g : ℤ, EuclidOutput a₀ a₁ g := by
  have hodd : ∀ m : ℕ, remSeq a₀ a₁ (1 + 2*m) ≠ 0 →
      remSeq a₀ a₁ (1 + 2*m) + (m : ℤ) ≤ a₁ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [remSeq, Nat.cast_zero, add_zero]; exact le_refl a₁
    | succ m ih =>
      intro hne
      have hprev_ne : remSeq a₀ a₁ (1 + 2*m) ≠ 0 := by
        intro hz
        apply hne
        have hz2 := rem_zero_succ a₀ a₁ (1 + 2*m) (by omega) hz
        have hz3 := rem_zero_succ a₀ a₁ (1 + 2*m + 1) (by omega) hz2
        have heq : 1 + 2*(m+1) = 1 + 2*m + 1 + 1 := by ring
        rw [heq]; exact hz3
      have hle := ih hprev_ne
      have hlt : remSeq a₀ a₁ (1 + 2*(m+1)) < remSeq a₀ a₁ (1 + 2*m) := by
        have hcond2 : remSeq a₀ a₁ (2*m+2) ≠ 0 := by
          intro hz
          apply hne
          have hz2 := rem_zero_succ a₀ a₁ (2*m+2) (by omega) hz
          have heq : 1 + 2*(m+1) = 2*m + 2 + 1 := by ring
          rw [heq]; exact hz2
        have hstep1 := rem_lt a₀ a₁ h₀ h₁ (2*m+1) hcond2
        have hcond1 : remSeq a₀ a₁ (2*m+1) ≠ 0 := by
          have he2 : (2*m+1) = 1 + 2*m := by ring
          rw [he2]; exact hprev_ne
        have hstep2 := rem_lt a₀ a₁ h₀ h₁ (2*m) hcond1
        have e1 : 1 + 2*(m+1) = 2*m + 1 + 2 := by ring
        have e2 : 1 + 2*m = 2*m + 1 := by ring
        rw [e1, e2]
        exact lt_of_lt_of_le hstep1 (le_of_lt hstep2)
      have hge : (0:ℤ) ≤ remSeq a₀ a₁ (1 + 2*m) := rem_nonneg a₀ a₁ h₀ h₁ _
      have hcast : (((m+1 : ℕ)) : ℤ) = (m : ℤ) + 1 := by simp
      rw [hcast]
      omega
  have hex : ∃ n : ℕ, remSeq a₀ a₁ n = 0 := by
    by_contra hcon
    push_neg at hcon
    set m := a₁.natAbs + 1 with hm
    have hbound := hodd m (hcon _)
    have hnn := rem_nonneg a₀ a₁ h₀ h₁ (1 + 2*m)
    have hcast : ((m : ℕ) : ℤ) = a₁ + 1 := by
      have hna : ((a₁.natAbs : ℕ) : ℤ) = a₁ := Int.natAbs_of_nonneg (by omega)
      rw [hm]; simp only [Nat.cast_add, Nat.cast_one]; rw [hna]
    rw [hcast] at hbound
    omega
  set k₀ := Nat.find hex with hk₀def
  have hk₀ : remSeq a₀ a₁ k₀ = 0 := Nat.find_spec hex
  have hk₀ge : 2 ≤ k₀ := by
    rcases Nat.lt_or_ge k₀ 2 with h | h
    · interval_cases k₀
      · simp only [remSeq] at hk₀; omega
      · simp only [remSeq] at hk₀; omega
    · exact h
  refine ⟨remSeq a₀ a₁ (k₀ - 1), k₀ - 1, ?_, ?_, rfl⟩
  · have hlt : k₀ - 1 < k₀ := by omega
    have := Nat.find_min hex hlt
    exact fun h0 => this h0
  · have : k₀ - 1 + 1 = k₀ := by omega
    rw [this]; exact hk₀


theorem bezXSucc (a₀ a₁ : ℤ) (i : ℕ) :
    bezX a₀ a₁ (i+2) = bezX a₀ a₁ i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) * bezX a₀ a₁ (i+1) := by
  rw [bezX.eq_3]

theorem bezYSucc (a₀ a₁ : ℤ) (i : ℕ) :
    bezY a₀ a₁ (i+2) = bezY a₀ a₁ i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) * bezY a₀ a₁ (i+1) := by
  rw [bezY.eq_3]

theorem bezout (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ)
    (h_nez : ∀ j : ℕ, j ≤ i → remSeq a₀ a₁ j ≠ 0) :
    a₀ * bezX a₀ a₁ i + a₁ * bezY a₀ a₁ i = remSeq a₀ a₁ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 =>
      simp only [bezX, bezY, remSeq]
      ring
    | 1 =>
      simp only [bezX, bezY, remSeq]
      ring
    | (i+2) =>
      have ih_i : a₀ * bezX a₀ a₁ i + a₁ * bezY a₀ a₁ i = remSeq a₀ a₁ i :=
        ih i (by omega) (fun j hj => h_nez j (by omega))
      have ih_i1 : a₀ * bezX a₀ a₁ (i+1) + a₁ * bezY a₀ a₁ (i+1) = remSeq a₀ a₁ (i+1) :=
        ih (i+1) (by omega) (fun j hj => h_nez j (by omega))
      have hstep : a₀ * bezX a₀ a₁ (i+2) + a₁ * bezY a₀ a₁ (i+2)
          = remSeq a₀ a₁ i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) * remSeq a₀ a₁ (i+1) := by
        rw [bezXSucc, bezYSucc]
        linear_combination ih_i - (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) * ih_i1
      rw [hstep]
      have hne : remSeq a₀ a₁ (i+1) ≠ 0 := h_nez (i+1) (by omega)
      rw [remSucc_of_ne a₀ a₁ i hne]
      have hdecomp := Int.mul_ediv_add_emod (remSeq a₀ a₁ i) (remSeq a₀ a₁ (i+1))
      rw [mul_comm (remSeq a₀ a₁ i / remSeq a₀ a₁ (i+1)) (remSeq a₀ a₁ (i+1))]
      omega

theorem remSucc_pred (a₀ a₁ : ℤ) (j : ℕ) (hj : 1 ≤ j) (hne : remSeq a₀ a₁ j ≠ 0) :
    remSeq a₀ a₁ (j+1) = remSeq a₀ a₁ (j-1) % remSeq a₀ a₁ j := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have h := remSucc_of_ne a₀ a₁ t hne
  have e1 : t + 1 - 1 = t := by omega
  have e2 : t + 1 + 1 = t + 2 := by ring
  rw [e1, e2]
  exact h

theorem exists_ext_output (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    ∃ g x y : ℤ, ExtEuclidOutput a₀ a₁ g x y := by
  obtain ⟨g, k, hkne, hk1, hg⟩ := exists_remSeq_output a₀ a₁ h₀ h₁
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp only [remSeq] at hk1
      omega
    · exact h
  refine ⟨remSeq a₀ a₁ k, bezX a₀ a₁ k, bezY a₀ a₁ k, k, hkpos, ?_, ?_, rfl, rfl, rfl⟩
  · intro j hj1 hjlt hdvd
    have hne_next : remSeq a₀ a₁ (j+1) ≠ 0 :=
      rem_ne_of_le a₀ a₁ h₀ h₁ k (j+1) hkne (by omega)
    have hne_j : remSeq a₀ a₁ j ≠ 0 :=
      rem_ne_of_le a₀ a₁ h₀ h₁ k j hkne (by omega)
    have hmod := remSucc_pred a₀ a₁ j hj1 hne_j
    rw [Int.emod_eq_zero_of_dvd hdvd] at hmod
    exact hne_next hmod
  · exact last_dvd_prev a₀ a₁ h₀ h₁ k hkne hk1 hkpos

theorem rem_ne_of_ext (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ)
    (hi1 : 1 ≤ i)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < i → ¬ remSeq a₀ a₁ j ∣ remSeq a₀ a₁ (j - 1))
    (hdvd : remSeq a₀ a₁ i ∣ remSeq a₀ a₁ (i - 1)) :
    ∀ j : ℕ, j ≤ i → remSeq a₀ a₁ j ≠ 0 := by
  obtain ⟨g, k, hkne, hk1, hg⟩ := exists_remSeq_output a₀ a₁ h₀ h₁
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp only [remSeq] at hk1
      omega
    · exact h
  have hik : i = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne_i : remSeq a₀ a₁ i ≠ 0 :=
        rem_ne_of_le a₀ a₁ h₀ h₁ k i hkne (by omega)
      have hne_next : remSeq a₀ a₁ (i+1) ≠ 0 :=
        rem_ne_of_le a₀ a₁ h₀ h₁ k (i+1) hkne (by omega)
      have hmod := remSucc_pred a₀ a₁ i hi1 hne_i
      rw [Int.emod_eq_zero_of_dvd hdvd] at hmod
      exact hne_next hmod
    · exact hmin k hkpos hgt (last_dvd_prev a₀ a₁ h₀ h₁ k hkne hk1 hkpos)
  intro j hj
  rw [hik] at hj
  exact rem_ne_of_le a₀ a₁ h₀ h₁ k j hkne hj

theorem isGCD_of_ext (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) (i : ℕ)
    (hi1 : 1 ≤ i)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < i → ¬ remSeq a₀ a₁ j ∣ remSeq a₀ a₁ (j - 1))
    (hdvd : remSeq a₀ a₁ i ∣ remSeq a₀ a₁ (i - 1)) :
    IsGCD a₀ a₁ (remSeq a₀ a₁ i) := by
  obtain ⟨g, k, hkne, hk1, hg⟩ := exists_remSeq_output a₀ a₁ h₀ h₁
  have hkpos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp only [remSeq] at hk1
      omega
    · exact h
  have hik : i = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- i < k
      have hne_i : remSeq a₀ a₁ i ≠ 0 :=
        rem_ne_of_le a₀ a₁ h₀ h₁ k i hkne (by omega)
      have hne_next : remSeq a₀ a₁ (i+1) ≠ 0 :=
        rem_ne_of_le a₀ a₁ h₀ h₁ k (i+1) hkne (by omega)
      have hmod := remSucc_pred a₀ a₁ i hi1 hne_i
      rw [Int.emod_eq_zero_of_dvd hdvd] at hmod
      exact hne_next hmod
    · -- k < i, contradicts minimality at k
      exact hmin k hkpos hgt (last_dvd_prev a₀ a₁ h₀ h₁ k hkne hk1 hkpos)
  rw [hik]
  have hstep : remSeq a₀ a₁ k ∣ remSeq a₀ a₁ (k-1) :=
    last_dvd_prev a₀ a₁ h₀ h₁ k hkne hk1 hkpos
  have hdvd_all : ∀ j : ℕ, j ≤ k → remSeq a₀ a₁ k ∣ remSeq a₀ a₁ j :=
    fun j hj => dvd_all_backward a₀ a₁ h₀ h₁ k hkne hstep j hj
  have hnn := rem_nonneg a₀ a₁ h₀ h₁ k
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have h := hdvd_all 0 (by omega)
    simpa only [remSeq] using h
  · have h := hdvd_all 1 hkpos
    simpa only [remSeq] using h
  · intro c hc₀ hc₁
    exact dvd_all_of_dvd01 a₀ a₁ h₀ h₁ c hc₀ hc₁ k

theorem theorem_8_16 (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    (∃ g x y : ℤ, ExtEuclidOutput a₀ a₁ g x y) ∧
      ∀ g x y : ℤ, ExtEuclidOutput a₀ a₁ g x y → IsGCD a₀ a₁ g ∧ a₀ * x + a₁ * y = g := by
  refine ⟨exists_ext_output a₀ a₁ h₀ h₁, ?_⟩
  intro g x y hg
  obtain ⟨i, hi1, hmin, hdvd, rfl, rfl, rfl⟩ := hg
  exact ⟨isGCD_of_ext a₀ a₁ h₀ h₁ i hi1 hmin hdvd, bezout a₀ a₁ h₀ h₁ i (rem_ne_of_ext a₀ a₁ h₀ h₁ i hi1 hmin hdvd)⟩

end AHU.Arith

theorem solution (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    (∃ g x y : ℤ, AHU.Arith.ExtEuclidOutput a₀ a₁ g x y) ∧
      ∀ g x y : ℤ, AHU.Arith.ExtEuclidOutput a₀ a₁ g x y →
        AHU.Arith.IsGCD a₀ a₁ g ∧ a₀ * x + a₁ * y = g :=
  AHU.Arith.theorem_8_16 a₀ a₁ h₀ h₁

