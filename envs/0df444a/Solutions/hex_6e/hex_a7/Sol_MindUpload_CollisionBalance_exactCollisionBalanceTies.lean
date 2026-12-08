-- Prove2me | solution 1 for MindUpload.CollisionBalance.exactCollisionBalanceTies
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:32:12.322105+00:00
-- url     : https://prove2.me/submissions/d0d4da9c-e1ab-492c-a831-46d5f084e10b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators

lemma auxCollision_excess_eq (ci ki vi lam : ℤ) :
    (vi * (vi - 1) + (ci - vi) * (ci - vi - 1))
      - (ki * (ki - 1) + (ci - ki) * (ci - ki - 1))
      - 2 * lam * (vi - ki)
    = 2 * (vi - ki) * ((vi - ki) + (2 * ki - ci - lam)) := by ring

lemma auxCollision_excess_nonneg {ci ki vi lam : ℤ}
    (hk0 : 0 ≤ ki) (hkc : ki ≤ ci) (hv0 : 0 ≤ vi) (hvc : vi ≤ ci)
    (hlo : 0 < ki → 2 * ki - ci - 1 ≤ lam)
    (hhi : ki < ci → lam ≤ 2 * ki - ci + 1) :
    0 ≤ (vi * (vi - 1) + (ci - vi) * (ci - vi - 1))
      - (ki * (ki - 1) + (ci - ki) * (ci - ki - 1))
      - 2 * lam * (vi - ki) := by
  rw [auxCollision_excess_eq]
  rcases lt_trichotomy (vi - ki) 0 with h | h | h
  · have hki : 0 < ki := by omega
    have h1 := hlo hki
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · rw [h]; simp
  · have hkci : ki < ci := by omega
    have h1 := hhi hkci
    exact mul_nonneg (by omega) (by omega)

lemma auxCollision_excess_eq_zero {ci ki vi lam : ℤ}
    (hk0 : 0 ≤ ki) (hkc : ki ≤ ci) (hv0 : 0 ≤ vi) (hvc : vi ≤ ci)
    (hlo : 0 < ki → 2 * ki - ci - 1 ≤ lam)
    (hhi : ki < ci → lam ≤ 2 * ki - ci + 1)
    (hex : (vi * (vi - 1) + (ci - vi) * (ci - vi - 1))
      - (ki * (ki - 1) + (ci - ki) * (ci - ki - 1))
      - 2 * lam * (vi - ki) = 0) :
    vi = ki ∨ (vi = ki + 1 ∧ lam = 2 * ki - ci + 1)
      ∨ (vi = ki - 1 ∧ lam = 2 * ki - ci - 1) := by
  rw [auxCollision_excess_eq] at hex
  have hcases : vi - ki = 0 ∨ (vi - ki) + (2 * ki - ci - lam) = 0 := by
    rcases mul_eq_zero.mp hex with h | h
    · left; omega
    · right; exact h
  rcases hcases with h0 | hX
  · left; omega
  rcases lt_trichotomy (vi - ki) 0 with h | h | h
  · right; right
    have hki : 0 < ki := by omega
    have h1 := hlo hki
    constructor <;> omega
  · left; omega
  · right; left
    have hkci : ki < ci := by omega
    have h1 := hhi hkci
    constructor <;> omega

lemma auxCollision_excess_eq_of_disj {ci ki vi lam : ℤ}
    (h : vi = ki ∨ (vi = ki + 1 ∧ lam = 2 * ki - ci + 1)
      ∨ (vi = ki - 1 ∧ lam = 2 * ki - ci - 1)) :
    (vi * (vi - 1) + (ci - vi) * (ci - vi - 1))
      - (ki * (ki - 1) + (ci - ki) * (ci - ki - 1))
      - 2 * lam * (vi - ki) = 0 := by
  rw [auxCollision_excess_eq]
  rcases h with rfl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · simp
  · rw [hl]; ring
  · rw [hl]; ring

lemma auxCollision_sum_pair_diff {α : Type} [DecidableEq α] [Fintype α]
    {f g : α → ℤ} {a b : α} (hab : a ≠ b)
    (hfg : ∀ x, x ≠ a → x ≠ b → f x = g x) :
    (∑ x, f x) = (∑ x, g x) + (f a - g a) + (f b - g b) := by
  have h1 := Finset.sum_add_sum_compl ({a, b} : Finset α) f
  have h2 := Finset.sum_add_sum_compl ({a, b} : Finset α) g
  have hf : (∑ x ∈ ({a, b} : Finset α), f x) = f a + f b := Finset.sum_pair hab
  have hg : (∑ x ∈ ({a, b} : Finset α), g x) = g a + g b := Finset.sum_pair hab
  have hc : (∑ x ∈ ({a, b} : Finset α)ᶜ, f x) = (∑ x ∈ ({a, b} : Finset α)ᶜ, g x) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx2 := Finset.mem_compl.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
    exact hfg x hx2.1 hx2.2
  omega

theorem solution (n : ℕ) (c k : Fin n → ℤ)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ c i) :
    let F : (Fin n → ℤ) → ℤ := fun v =>
      ∑ i, (v i * (v i - 1) + (c i-v i)*(c i-v i-1))
    (∀ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
      (∑ i, v i) = (∑ i, k i) → F k ≤ F v) ↔
    ∃ lam : ℤ, (∀ i, 0 < k i → 2*k i-c i-1 ≤ lam) ∧
      (∀ j, k j < c j → lam ≤ 2*k j-c j+1) ∧
      ∀ v : Fin n → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
        (∑ i, v i) = (∑ i, k i) →
        (F v = F k ↔ ∀ i, v i = k i ∨
          (v i = k i + 1 ∧ lam = 2*k i-c i+1) ∨
          (v i = k i - 1 ∧ lam = 2*k i-c i-1)) := by
  intro F
  have hF : ∀ v : Fin n → ℤ, F v
      = ∑ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1)) := fun _ => rfl
  simp only [hF]
  have per_le : ∀ (lam : ℤ),
      (∀ i, 0 < k i → 2 * k i - c i - 1 ≤ lam) →
      (∀ j, k j < c j → lam ≤ 2 * k j - c j + 1) →
      ∀ (v : Fin n → ℤ), (∀ i, 0 ≤ v i ∧ v i ≤ c i) → ∀ i,
        (k i * (k i - 1) + (c i - k i) * (c i - k i - 1)) + 2 * lam * (v i - k i)
          ≤ (v i * (v i - 1) + (c i - v i) * (c i - v i - 1)) := by
    intro lam hlo hhi v hv i
    have hnn := auxCollision_excess_nonneg (hk i).1 (hk i).2 (hv i).1 (hv i).2
      (fun hpos => hlo i hpos) (fun hlt => hhi i hlt)
    linarith
  have sum_eq_aux : ∀ (lam : ℤ) (v : Fin n → ℤ),
      (∑ i, ((k i * (k i - 1) + (c i - k i) * (c i - k i - 1))
        + 2 * lam * (v i - k i)))
      = (∑ i, (k i * (k i - 1) + (c i - k i) * (c i - k i - 1)))
        + 2 * lam * ((∑ i, v i) - (∑ i, k i)) := by
    intro lam v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have sum_le : ∀ (lam : ℤ),
      (∀ i, 0 < k i → 2 * k i - c i - 1 ≤ lam) →
      (∀ j, k j < c j → lam ≤ 2 * k j - c j + 1) →
      ∀ (v : Fin n → ℤ), (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
        (∑ i, v i) = (∑ i, k i) →
        (∑ i, (k i * (k i - 1) + (c i - k i) * (c i - k i - 1)))
          ≤ (∑ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1))) := by
    intro lam hlo hhi v hv hsum
    have hle : (∑ i, ((k i * (k i - 1) + (c i - k i) * (c i - k i - 1))
          + 2 * lam * (v i - k i)))
        ≤ (∑ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1))) :=
      Finset.sum_le_sum (fun i _ => per_le lam hlo hhi v hv i)
    have heq := sum_eq_aux lam v
    simp [hsum] at heq
    linarith
  have tie_char : ∀ (lam : ℤ),
      (∀ i, 0 < k i → 2 * k i - c i - 1 ≤ lam) →
      (∀ j, k j < c j → lam ≤ 2 * k j - c j + 1) →
      ∀ (v : Fin n → ℤ), (∀ i, 0 ≤ v i ∧ v i ≤ c i) →
        (∑ i, v i) = (∑ i, k i) →
        ((∑ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1)))
          = (∑ i, (k i * (k i - 1) + (c i - k i) * (c i - k i - 1)))
        ↔ ∀ i, v i = k i ∨ (v i = k i + 1 ∧ lam = 2 * k i - c i + 1)
          ∨ (v i = k i - 1 ∧ lam = 2 * k i - c i - 1)) := by
    intro lam hlo hhi v hv hsum
    constructor
    · intro hEq i
      have hle_i : ∀ j ∈ Finset.univ,
          (k j * (k j - 1) + (c j - k j) * (c j - k j - 1)) + 2 * lam * (v j - k j)
            ≤ (v j * (v j - 1) + (c j - v j) * (c j - v j - 1)) :=
        fun j _ => per_le lam hlo hhi v hv j
      have hsum_eq : (∑ j, ((k j * (k j - 1) + (c j - k j) * (c j - k j - 1))
            + 2 * lam * (v j - k j)))
          = (∑ j, (v j * (v j - 1) + (c j - v j) * (c j - v j - 1))) := by
        rw [sum_eq_aux lam v]
        simp [hsum, hEq]
      have hper := (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_eq i (Finset.mem_univ i)
      exact auxCollision_excess_eq_zero (hk i).1 (hk i).2 (hv i).1 (hv i).2
        (fun hpos => hlo i hpos) (fun hlt => hhi i hlt) (by linarith)
    · intro hdisj
      have hper : ∀ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1))
          = (k i * (k i - 1) + (c i - k i) * (c i - k i - 1))
            + 2 * lam * (v i - k i) := by
        intro i
        have hz := auxCollision_excess_eq_of_disj (hdisj i)
        linarith
      calc (∑ i, (v i * (v i - 1) + (c i - v i) * (c i - v i - 1)))
          = (∑ i, ((k i * (k i - 1) + (c i - k i) * (c i - k i - 1))
              + 2 * lam * (v i - k i))) :=
            Finset.sum_congr rfl (fun i _ => hper i)
        _ = (∑ i, (k i * (k i - 1) + (c i - k i) * (c i - k i - 1))) := by
            rw [sum_eq_aux lam v]; simp [hsum]
  constructor
  · intro hopt
    by_cases hA : ∃ i, 0 < k i
    · obtain ⟨i0, hi0⟩ := hA
      set S := Finset.univ.filter (fun i => 0 < k i) with hSdef
      have hSne : S.Nonempty := ⟨i0, by simp [hSdef, hi0]⟩
      set lamA := S.sup' hSne (fun i => 2 * k i - c i - 1) with hlamA
      have hloA : ∀ i, 0 < k i → 2 * k i - c i - 1 ≤ lamA := by
        intro i hi
        have hmem : i ∈ S := by simp [hSdef, hi]
        rw [hlamA]
        exact Finset.le_sup' (fun i => 2 * k i - c i - 1) hmem
      obtain ⟨istar, hstar_mem, hstar_eq⟩ :=
        Finset.exists_mem_eq_sup' hSne (fun i => 2 * k i - c i - 1)
      rw [← hlamA] at hstar_eq
      have histar : 0 < k istar := by
        have h2 := (Finset.mem_filter.mp hstar_mem).2
        exact h2
      by_cases hB : ∃ j, k j < c j
      · have hhiA : ∀ j, k j < c j → lamA ≤ 2 * k j - c j + 1 := by
          intro j hj
          by_cases hle : lamA ≤ 2 * k j - c j + 1
          · exact hle
          · exfalso
            have hgt : 2 * k j - c j + 1 < lamA := by omega
            by_cases hij : istar = j
            · subst hij; omega
            · set v := Function.update (Function.update k istar (k istar - 1)) j (k j + 1) with hvdef
              have hvj : v j = k j + 1 := by simp [hvdef]
              have hvi : v istar = k istar - 1 := by simp [hvdef, hij]
              have hvother : ∀ t, t ≠ j → t ≠ istar → v t = k t := by
                intro t htj hti
                simp [hvdef, htj, hti]
              have hvfeas : ∀ t, 0 ≤ v t ∧ v t ≤ c t := by
                intro t
                by_cases htj : t = j
                · subst htj
                  rw [hvj]
                  have h1 := hk t
                  constructor <;> omega
                · by_cases hti : t = istar
                  · subst hti
                    rw [hvi]
                    have h1 := hk t
                    constructor <;> omega
                  · rw [hvother t htj hti]
                    exact hk t
              have hsumv : (∑ t, v t) = (∑ t, k t) := by
                have hdiff : (∑ t, v t)
                    = (∑ t, k t) + (v istar - k istar) + (v j - k j) :=
                  auxCollision_sum_pair_diff hij (fun t hti htj => hvother t htj hti)
                rw [hvi, hvj] at hdiff
                omega
              have hFdiff : (∑ t, (v t * (v t - 1) + (c t - v t) * (c t - v t - 1)))
                  = (∑ t, (k t * (k t - 1) + (c t - k t) * (c t - k t - 1)))
                    + ((v istar * (v istar - 1) + (c istar - v istar) * (c istar - v istar - 1))
                      - (k istar * (k istar - 1) + (c istar - k istar) * (c istar - k istar - 1)))
                    + ((v j * (v j - 1) + (c j - v j) * (c j - v j - 1))
                      - (k j * (k j - 1) + (c j - k j) * (c j - k j - 1))) :=
                auxCollision_sum_pair_diff hij (fun t hti htj => by rw [hvother t htj hti])
              have hstepj : (k j + 1) * ((k j + 1) - 1)
                    + (c j - (k j + 1)) * (c j - (k j + 1) - 1)
                    - (k j * (k j - 1) + (c j - k j) * (c j - k j - 1))
                  = 2 * (2 * k j - c j + 1) := by ring
              have hstepi : (k istar - 1) * ((k istar - 1) - 1)
                    + (c istar - (k istar - 1)) * (c istar - (k istar - 1) - 1)
                    - (k istar * (k istar - 1) + (c istar - k istar) * (c istar - k istar - 1))
                  = -2 * (2 * k istar - c istar - 1) := by ring
              rw [hvi, hvj] at hFdiff
              have hoptv := hopt v hvfeas hsumv
              omega
        exact ⟨lamA, hloA, hhiA, fun v hv hsum => tie_char lamA hloA hhiA v hv hsum⟩
      · have hloA' := hloA
        have hhiA : ∀ j, k j < c j → lamA ≤ 2 * k j - c j + 1 :=
          fun j hj => (hB ⟨j, hj⟩).elim
        exact ⟨lamA, hloA', hhiA, fun v hv hsum => tie_char lamA hloA' hhiA v hv hsum⟩
    · by_cases hB : ∃ j, k j < c j
      · obtain ⟨j0, hj0⟩ := hB
        set T := Finset.univ.filter (fun j => k j < c j) with hTdef
        have hTne : T.Nonempty := ⟨j0, by simp [hTdef, hj0]⟩
        set lamB := T.inf' hTne (fun j => 2 * k j - c j + 1) with hlamB
        have hhiB : ∀ j, k j < c j → lamB ≤ 2 * k j - c j + 1 := by
          intro j hj
          have hmem : j ∈ T := by simp [hTdef, hj]
          rw [hlamB]
          exact Finset.inf'_le (fun j => 2 * k j - c j + 1) hmem
        have hloB : ∀ i, 0 < k i → 2 * k i - c i - 1 ≤ lamB :=
          fun i hi => (hA ⟨i, hi⟩).elim
        exact ⟨lamB, hloB, hhiB, fun v hv hsum => tie_char lamB hloB hhiB v hv hsum⟩
      · have hlo0 : ∀ i, 0 < k i → 2 * k i - c i - 1 ≤ (0 : ℤ) :=
          fun i hi => (hA ⟨i, hi⟩).elim
        have hhi0 : ∀ j, k j < c j → (0 : ℤ) ≤ 2 * k j - c j + 1 :=
          fun j hj => (hB ⟨j, hj⟩).elim
        exact ⟨0, hlo0, hhi0, fun v hv hsum => tie_char 0 hlo0 hhi0 v hv hsum⟩
  · rintro ⟨lam, hlo, hhi, -⟩
    intro v hv hsum
    exact sum_le lam hlo hhi v hv hsum
