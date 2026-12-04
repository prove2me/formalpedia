-- Prove2me | solution 1 for EmulationResponseTimes.unique_deadline_in_window
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:12:51.101193+00:00
-- url     : https://prove2.me/submissions/411066bc-36f4-4564-95a1-72efdffd26ff

import Mathlib

theorem solution (slow fast lo hi : ℝ)
    (hs : 0 < slow) (hf : slow < fast) (hlo : 0 ≤ lo) (hwindow : lo ≤ hi) :
    let peak := Real.log (fast / slow) / (fast - slow)
    let chosen := max lo (min hi peak)
    let gap (t : ℝ) := Real.exp (-slow * t) - Real.exp (-fast * t)
    lo ≤ chosen ∧ chosen ≤ hi ∧
      ∀ t : ℝ, lo ≤ t → t ≤ hi →
        gap t ≤ gap chosen ∧ (gap t = gap chosen ↔ t = chosen) := by
  dsimp only
  set p : ℝ := Real.log (fast / slow) / (fast - slow) with hp_def
  let f : ℝ → ℝ := fun t => Real.exp (-slow * t) - Real.exp (-fast * t)
  change lo ≤ max lo (min hi p) ∧ max lo (min hi p) ≤ hi ∧
    ∀ t : ℝ, lo ≤ t → t ≤ hi →
      f t ≤ f (max lo (min hi p)) ∧
        (f t = f (max lo (min hi p)) ↔ t = max lo (min hi p))
  have hfastpos : 0 < fast := by linarith
  have hb_a : 0 < fast - slow := by linarith
  have hratio : 1 < fast / slow := (one_lt_div hs).mpr hf
  have hlogdiv : Real.log (fast / slow) = Real.log fast - Real.log slow :=
    Real.log_div (ne_of_gt hfastpos) (ne_of_gt hs)
  have hp_eq : (fast - slow) * p = Real.log fast - Real.log slow := by
    rw [hp_def, hlogdiv]
    field_simp
  have hp_key : Real.log fast - Real.log slow = (fast - slow) * p := hp_eq.symm
  -- the critical point satisfies slow * exp (-slow p) = fast * exp (-fast p)
  have hp_exp : slow * Real.exp (-slow * p) = fast * Real.exp (-fast * p) := by
    refine Real.log_injOn_pos (mul_pos hs (Real.exp_pos _))
      (mul_pos hfastpos (Real.exp_pos _)) ?_
    rw [Real.log_mul (ne_of_gt hs) (Real.exp_ne_zero _),
        Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
        Real.log_exp, Real.log_exp]
    linarith
  -- derivative of the gap function
  have hderiv : ∀ t : ℝ,
      HasDerivAt f (fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-slow * t)) (Real.exp (-slow * t) * (-slow)) t := by
      have hlin : HasDerivAt (fun t : ℝ => -slow * t) (-slow) t := by
        simpa using (hasDerivAt_id t).const_mul (-slow)
      simpa using hlin.exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-fast * t)) (Real.exp (-fast * t) * (-fast)) t := by
      have hlin : HasDerivAt (fun t : ℝ => -fast * t) (-fast) t := by
        simpa using (hasDerivAt_id t).const_mul (-fast)
      simpa using hlin.exp
    have h := h1.sub h2
    have hval : Real.exp (-slow * t) * (-slow) - Real.exp (-fast * t) * (-fast) =
        fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t) := by ring
    rw [hval] at h
    exact h
  have hderiv_eq : ∀ t : ℝ,
      deriv f t = fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t) :=
    fun t => (hderiv t).deriv
  have hsign_pos : ∀ t : ℝ, 0 < deriv f t ↔ t < p := by
    intro t
    rw [hderiv_eq t, sub_pos]
    have hA : 0 < slow * Real.exp (-slow * t) := mul_pos hs (Real.exp_pos _)
    have hB : 0 < fast * Real.exp (-fast * t) := mul_pos hfastpos (Real.exp_pos _)
    rw [← Real.log_lt_log_iff hA hB,
      Real.log_mul (ne_of_gt hs) (Real.exp_ne_zero _),
      Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
    have hiff : Real.log slow + (-slow) * t < Real.log fast + (-fast) * t ↔
        (fast - slow) * t < (fast - slow) * p := by
      constructor <;> intro h <;> linarith
    rw [hiff, mul_lt_mul_iff_right₀ hb_a]
  have hsign_neg : ∀ t : ℝ, deriv f t < 0 ↔ p < t := by
    intro t
    rw [hderiv_eq t, sub_neg]
    have hA : 0 < slow * Real.exp (-slow * t) := mul_pos hs (Real.exp_pos _)
    have hB : 0 < fast * Real.exp (-fast * t) := mul_pos hfastpos (Real.exp_pos _)
    rw [← Real.log_lt_log_iff hB hA,
      Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
      Real.log_mul (ne_of_gt hs) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
    have hiff : Real.log fast + (-fast) * t < Real.log slow + (-slow) * t ↔
        (fast - slow) * p < (fast - slow) * t := by
      constructor <;> intro h <;> linarith
    rw [hiff, mul_lt_mul_iff_right₀ hb_a]
  have hcont : Continuous f := by
    change Continuous (fun t : ℝ => Real.exp (-slow * t) - Real.exp (-fast * t))
    fun_prop
  have hmono : StrictMonoOn f (Set.Iic p) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic p) hcont.continuousOn ?_
    intro x hx
    rw [interior_Iic] at hx
    exact (hsign_pos x).mpr (by simpa using hx)
  have hanti : StrictAntiOn f (Set.Ici p) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici p) hcont.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    exact (hsign_neg x).mpr (by simpa using hx)
  have hmax_left : ∀ t : ℝ, t ≤ p → f t ≤ f p ∧ (f t = f p ↔ t = p) := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · exact (hmono ht (le_refl p) hlt).le
    · constructor
      · intro he
        exact hmono.injOn ht (le_refl p) he
      · intro h
        rw [h]
  have hmax_right : ∀ t : ℝ, p ≤ t → f t ≤ f p ∧ (f t = f p ↔ t = p) := by
    intro t ht
    constructor
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · exact le_rfl
      · exact (hanti (le_refl p) ht hlt).le
    · constructor
      · intro he
        exact (hanti.injOn (le_refl p) ht he.symm).symm
      · intro h
        rw [h]
  refine ⟨le_max_left _ _, max_le hwindow (min_le_left _ _), ?_⟩
  intro t htlo hthi
  by_cases h1 : p ≤ lo
  · -- peak is below the window: the gap is decreasing on [lo, hi]
    have hc : max lo (min hi p) = lo := by
      rw [min_eq_right (le_trans h1 hwindow), max_eq_left h1]
    have hle : f t ≤ f lo := by
      rcases eq_or_lt_of_le htlo with rfl | hlt
      · exact le_rfl
      · exact (hanti h1 (le_trans h1 htlo) hlt).le
    have heq : f t = f lo ↔ t = lo := by
      constructor
      · intro he
        exact (hanti.injOn h1 (le_trans h1 htlo) he.symm).symm
      · intro h
        rw [h]
    rw [hc]
    exact ⟨hle, heq⟩
  · have h1' : lo ≤ p := le_of_lt (lt_of_not_ge h1)
    by_cases h2 : p ≤ hi
    · -- peak lies in the window
      have hc : max lo (min hi p) = p := by
        rw [min_eq_right h2, max_eq_right h1']
      have hle : f t ≤ f p := by
        rcases le_total t p with htp | htp
        · exact (hmax_left t htp).1
        · exact (hmax_right t htp).1
      have heq : f t = f p ↔ t = p := by
        constructor
        · intro he
          rcases le_total t p with htp | htp
          · exact (hmax_left t htp).2.mp he
          · exact (hmax_right t htp).2.mp he
        · intro h
          rw [h]
      rw [hc]
      exact ⟨hle, heq⟩
    · -- peak is above the window: the gap is increasing on [lo, hi]
      have h2' : hi ≤ p := le_of_lt (lt_of_not_ge h2)
      have hc : max lo (min hi p) = hi := by
        rw [min_eq_left h2', max_eq_right hwindow]
      have ht_p : t ≤ p := le_trans hthi h2'
      have hle : f t ≤ f hi := by
        rcases eq_or_lt_of_le hthi with rfl | hlt
        · exact le_rfl
        · exact (hmono ht_p h2' hlt).le
      have heq : f t = f hi ↔ t = hi := by
        constructor
        · intro he
          exact hmono.injOn ht_p h2' he
        · intro h
          rw [h]
      rw [hc]
      exact ⟨hle, heq⟩
