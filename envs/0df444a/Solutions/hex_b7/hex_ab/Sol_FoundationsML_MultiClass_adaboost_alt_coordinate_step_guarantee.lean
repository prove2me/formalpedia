-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_alt_coordinate_step_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:59:28.961208+00:00
-- url     : https://prove2.me/submissions/d9691c7f-55a1-464c-a50c-41f7a2095df8

import Mathlib

theorem solution {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ)
    (hh : ∀ j z, -1 ≤ h j z ∧ h j z ≤ 1) (α : Fin N → ℝ) (j0 : Fin N)
    (hr : -1 < ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) ∧ ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) < 1) :
    (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, (α j + ((1 / 2) * Real.log ((1 + ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))) / (1 - ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))))) * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) ≤ Real.sqrt (1 - ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) ^ 2) * (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set G0 := (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) with hG0
  set w : Fin m → ℝ := fun i => Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) with hw
  set u : Fin m → ℝ := fun i => ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l)) with hu
  set r := ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))))) with hrdef
  have hwpos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  have hG0pos : 0 < G0 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => hwpos i) Finset.univ_nonempty
  have hu1 : ∀ i, -1 ≤ u i ∧ u i ≤ 1 := by
    intro i
    have hs : ∀ l, -1 ≤ (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) ∧ (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) ≤ 1 := by
      intro l
      obtain ⟨h1, h2⟩ := hh j0 (S i, l)
      cases y i l <;> simp <;> constructor <;> linarith
    have hsum1 : ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) ≤ k := by
      calc ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) ≤ ∑ _l : Fin k, (1 : ℝ) := Finset.sum_le_sum fun l _ => (hs l).2
        _ = k := by simp
    have hsum2 : -(k : ℝ) ≤ ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) := by
      calc -(k : ℝ) = ∑ _l : Fin k, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun l _ => (hs l).1
    simp only [hu]
    have e : ∀ t : ℝ, 1 / (k : ℝ) * t = t / k := fun t => by ring
    rw [e]
    constructor
    · rw [le_div_iff₀ hk']; linarith
    · rw [div_le_iff₀ hk']; linarith
  have hlin : ∀ (η : ℝ) (i : Fin m),
      Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l))) =
      w i * Real.exp (-η * u i) := by
    intro η i
    have hsj : ∀ l, ∑ j, (α j + η * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l) =
        ∑ j, α j * h j (S i, l) + η * h j0 (S i, l) := by
      intro l
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j0) h
    simp only [hsj, hw, hu, ← Real.exp_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib]
    have hb : ∑ l, (if y i l then (1 : ℝ) else -1) * (η * h j0 (S i, l)) =
        η * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hb]; ring
  have hconv : ∀ (η : ℝ) (t : ℝ), -1 ≤ t → t ≤ 1 →
      Real.exp (-η * t) ≤ (1 + t) / 2 * Real.exp (-η) + (1 - t) / 2 * Real.exp η := by
    intro η t ht1 ht2
    have := convexOn_exp.2 (Set.mem_univ (-η)) (Set.mem_univ η)
      (show (0:ℝ) ≤ (1 + t) / 2 by linarith) (show (0:ℝ) ≤ (1 - t) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at this
    have e : (1 + t) / 2 * -η + (1 - t) / 2 * η = -η * t := by ring
    rw [e] at this
    exact this
  set η0 := ((1 / 2) * Real.log ((1 + ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))) / (1 - ((∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) * ((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * h j0 (S i, l))) / (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))))))) with hη0
  have hstep : (∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, (α j + η0 * (Pi.single j0 (1 : ℝ) : Fin N → ℝ) j) * h j (S i, l)))) ≤ (1 + r) / 2 * G0 * Real.exp (-η0) + (1 - r) / 2 * G0 * Real.exp η0 := by
    simp only [hlin]
    calc ∑ i, w i * Real.exp (-η0 * u i)
        ≤ ∑ i, w i * ((1 + u i) / 2 * Real.exp (-η0) + (1 - u i) / 2 * Real.exp η0) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hconv η0 (u i) (hu1 i).1 (hu1 i).2) (hwpos i).le
      _ = (1 + r) / 2 * G0 * Real.exp (-η0) + (1 - r) / 2 * G0 * Real.exp η0 := by
          have hwu : ∑ i, w i * u i = r * G0 := by
            rw [hrdef, div_mul_cancel₀ _ hG0pos.ne']
          have key : ∀ i, w i * ((1 + u i) / 2 * Real.exp (-η0) + (1 - u i) / 2 * Real.exp η0) =
              (Real.exp (-η0) / 2 + Real.exp η0 / 2) * w i +
              (Real.exp (-η0) / 2 - Real.exp η0 / 2) * (w i * u i) := fun i => by ring
          simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [← hG0, hwu]; ring
  have h1r : 0 < 1 + r := by linarith [hr.1]
  have h1r' : 0 < 1 - r := by linarith [hr.2]
  have he : Real.exp η0 = Real.sqrt ((1 + r) / (1 - r)) := by
    have : η0 = Real.log ((1 + r) / (1 - r)) / 2 := by rw [hη0]; ring
    rw [this, ← Real.log_sqrt (div_pos h1r h1r').le,
      Real.exp_log (Real.sqrt_pos.2 (div_pos h1r h1r'))]
  have hem : Real.exp (-η0) = Real.sqrt ((1 - r) / (1 + r)) := by
    rw [Real.exp_neg, he, ← Real.sqrt_inv, inv_div]
  refine hstep.trans (le_of_eq ?_)
  rw [he, hem, Real.sqrt_div' _ h1r'.le, Real.sqrt_div' _ h1r.le]
  have hsa := Real.sq_sqrt h1r.le
  have hsb := Real.sq_sqrt h1r'.le
  have hpa := Real.sqrt_pos.2 h1r
  have hpb := Real.sqrt_pos.2 h1r'
  have hprod : Real.sqrt (1 - r ^ 2) = Real.sqrt (1 + r) * Real.sqrt (1 - r) := by
    rw [← Real.sqrt_mul h1r.le]; congr 1; ring
  rw [hprod]
  field_simp
  rw [hsa, hsb]
  ring
