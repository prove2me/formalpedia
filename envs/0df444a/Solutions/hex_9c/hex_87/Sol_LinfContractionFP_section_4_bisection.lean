-- Prove2me | solution 1 for LinfContractionFP.section_4_bisection
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:45:23.929907+00:00
-- url     : https://prove2.me/submissions/db692ecc-19b0-4070-a5cb-d9fac29082cf

import Mathlib
import Definitions.hex_b1.hex_ae.Def_LinfContractionFP_IsContraction
import Definitions.hex_00.hex_6d.Def_LinfContractionFP_IsNearFixed
import Definitions.hex_b5.hex_e7.Def_LinfContractionFP_bisect

open LinfContractionFP

lemma bisectFP_forIn_inv {S : Type} (P : ℕ → S → Prop) (body : ℕ → S → Id (ForInStep S))
    (n : ℕ) (init : S) (h0 : P 0 init)
    (hs : ∀ i < n, ∀ s, P i s → ∃ s', body i s = pure (ForInStep.yield s') ∧ P (i + 1) s') :
    P n (Id.run (forIn (List.range n) init body)) := by
  have key : ∀ m k (s : S), k + m ≤ n → P k s →
      P (k + m) (Id.run (forIn (List.range' k m) s body)) := by
    intro m
    induction m with
    | zero => intro k s _ h; simpa using h
    | succ m ih =>
      intro k s hkm h
      obtain ⟨s', hb, hP⟩ := hs k (by omega) s h
      rw [List.range'_succ, List.forIn_cons]
      have := ih (k + 1) s' (by omega) hP
      rw [show k + 1 + m = k + (m + 1) by omega] at this
      simpa [Id.run, hb] using this
  simpa [List.range_eq_range'] using key n 0 init (by omega) h0

noncomputable def bisectFP_body (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ε : ℝ) :
    ℕ → ℝ × ℝ × ℕ → Id (ForInStep (ℝ × ℝ × ℕ)) := fun _ s =>
  if 2 * ε < s.2.1 - s.1 then
    if 0 ≤ f (fun _ => (s.1 + s.2.1) / 2) 0 - (s.1 + s.2.1) / 2 then
      pure (ForInStep.yield ((s.1 + s.2.1) / 2, s.2.1, s.2.2 + 1))
    else pure (ForInStep.yield (s.1, (s.1 + s.2.1) / 2, s.2.2 + 1))
  else pure (ForInStep.yield (s.1, s.2.1, s.2.2))

lemma bisectFP_eq (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (ε : ℝ) :
    bisect f ε =
      ((fun _ => ((Id.run (forIn (List.range (bisectIterations ε)) ((0 : ℝ), (1 : ℝ), (0 : ℕ))
          (bisectFP_body f ε))).1 + (Id.run (forIn (List.range (bisectIterations ε))
          ((0 : ℝ), (1 : ℝ), (0 : ℕ)) (bisectFP_body f ε))).2.1) / 2),
        (Id.run (forIn (List.range (bisectIterations ε)) ((0 : ℝ), (1 : ℝ), (0 : ℕ))
          (bisectFP_body f ε))).2.2) := rfl

lemma bisectFP_iter_bound (ε : ℝ) (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ bisectIterations ε ≤ 2 * ε ∧
      (bisectIterations ε : ℝ) ≤ 2 * (1 + max 0 (Real.log (1 / ε))) := by
  have hex : ∃ j, (1 / 2 : ℝ) ^ j ≤ 2 * ε := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 * ε by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨j, hj.le⟩
  have hN : bisectIterations ε = Nat.find hex := by
    unfold bisectIterations firstIndex
    rw [dif_pos hex]
  refine ⟨hN ▸ Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (bisectIterations ε) with h0 | hpos
  · rw [h0]; push_cast
    have := le_max_left 0 (Real.log (1 / ε)); linarith
  · obtain ⟨n, hn⟩ : ∃ n, bisectIterations ε = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hlt : 2 * ε < (1 / 2 : ℝ) ^ n := by
      have := Nat.find_min hex (show n < Nat.find hex by omega)
      exact lt_of_not_ge this
    have h2 : (2 : ℝ) ^ n < 1 / ε := by
      have hp : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [one_div_pow]
      rw [hp] at hlt
      have h2pos : (0 : ℝ) < 2 ^ n := by positivity
      rw [lt_div_iff₀ hε]
      rw [lt_div_iff₀ h2pos] at hlt
      nlinarith
    have hlog : (n : ℝ) * Real.log 2 < Real.log (1 / ε) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) h2
    have hl2 := Real.log_two_gt_d9
    have hm := le_max_right 0 (Real.log (1 / ε))
    rw [hn]; push_cast
    nlinarith [show (0 : ℝ) ≤ n by positivity]

theorem solution : ∃ C : ℝ, ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ f : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsContraction γ f → ∀ ε : ℝ, 0 < ε →
      IsNearFixed f ε (bisect f ε).1 ∧
        ((bisect f ε).2 : ℝ) ≤ C * (1 + max 0 (Real.log (1 / ε))) := by
  refine ⟨2, fun γ hγ0 hγ1 f hf ε hε => ?_⟩
  obtain ⟨hN, hNb⟩ := bisectFP_iter_bound ε hε
  set N := bisectIterations ε
  let P : ℕ → ℝ × ℝ × ℕ → Prop := fun i s =>
    0 ≤ s.1 ∧ s.1 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧
      (∀ y ∈ unitCube (Fin 1), f y = y → s.1 ≤ y 0 ∧ y 0 ≤ s.2.1) ∧
      s.2.1 - s.1 = (1 / 2 : ℝ) ^ s.2.2 ∧ s.2.2 ≤ i ∧ (s.2.1 - s.1 ≤ 2 * ε ∨ s.2.2 = i)
  have hcon : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ y ∈ unitCube (Fin 1), f y = y →
      |f (fun _ => m) 0 - y 0| ≤ (1 - γ) * |m - y 0| := by
    intro m hm0 hm1 y hy hfy
    have h := hf.2 (fun _ => m) (fun _ => ⟨hm0, hm1⟩) y hy
    rw [hfy] at h
    have e1 : ‖f (fun _ => m) - y‖ = |f (fun _ => m) 0 - y 0| := by
      rw [Pi.norm_def]; simp [Real.norm_eq_abs]
    have e2 : ‖(fun _ => m) - y‖ = |m - y 0| := by
      rw [Pi.norm_def]; simp [Real.norm_eq_abs]
    rw [e1, e2] at h
    exact h
  have h0 : P 0 ((0 : ℝ), (1 : ℝ), (0 : ℕ)) := by
    refine ⟨le_refl _, zero_le_one, le_refl _, fun y hy _ => hy 0, by norm_num, le_refl _,
      Or.inr rfl⟩
  have hs : ∀ i < N, ∀ s, P i s → ∃ s', bisectFP_body f ε i s = pure (ForInStep.yield s') ∧
      P (i + 1) s' := by
    rintro i - ⟨a, b, e⟩ ⟨ha0, hab, hb1, hfix, hlen, hei, hor⟩
    simp only at ha0 hab hb1 hfix hlen hei hor
    unfold bisectFP_body
    simp only
    by_cases hc : 2 * ε < b - a
    · have he : e = i := hor.resolve_left (by linarith)
      have hm0 : 0 ≤ (a + b) / 2 := by linarith
      have hm1 : (a + b) / 2 ≤ 1 := by linarith
      have hlen' : b - a = 2 * (1 / 2 : ℝ) ^ (e + 1) := by rw [hlen, pow_succ]; ring
      by_cases hv : 0 ≤ f (fun _ => (a + b) / 2) 0 - (a + b) / 2
      · refine ⟨((a + b) / 2, b, e + 1), by simp [hc, hv], ?_⟩
        refine ⟨hm0, by linarith, hb1, fun y hy hfy => ⟨?_, (hfix y hy hfy).2⟩,
          by simp only; linarith, by simp only; omega, Or.inr (by simp only; omega)⟩
        by_contra hlt
        push Not at hlt
        have h := hcon _ hm0 hm1 y hy hfy
        rw [abs_of_pos (by linarith : (0 : ℝ) < (a + b) / 2 - y 0)] at h
        have h2 := le_abs_self (f (fun _ => (a + b) / 2) 0 - y 0)
        nlinarith
      · refine ⟨(a, (a + b) / 2, e + 1), by simp [hc, hv], ?_⟩
        refine ⟨ha0, by linarith, hm1, fun y hy hfy => ⟨(hfix y hy hfy).1, ?_⟩,
          by simp only; linarith, by simp only; omega, Or.inr (by simp only; omega)⟩
        by_contra hlt
        push Not at hlt
        have h := hcon _ hm0 hm1 y hy hfy
        rw [abs_of_neg (by linarith : (a + b) / 2 - y 0 < 0)] at h
        have h2 := neg_abs_le (f (fun _ => (a + b) / 2) 0 - y 0)
        nlinarith
    · refine ⟨(a, b, e), by simp [hc], ?_⟩
      exact ⟨ha0, hab, hb1, hfix, hlen, by simp only; omega, Or.inl (by simp only; linarith)⟩
  have hres := bisectFP_forIn_inv P (bisectFP_body f ε) N _ h0 hs
  rw [bisectFP_eq]
  generalize Id.run (forIn (List.range N) ((0 : ℝ), (1 : ℝ), (0 : ℕ)) (bisectFP_body f ε)) = R
    at hres ⊢
  obtain ⟨a, b, e⟩ := R
  obtain ⟨ha0, hab, hb1, hfix, hlen, heN, hor⟩ := hres
  simp only at ha0 hab hb1 hfix hlen heN hor ⊢
  have hfin : b - a ≤ 2 * ε := by
    rcases hor with h | h
    · exact h
    · rw [hlen, h]; exact hN
  refine ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun y hy hfy => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hfix y hy hfy
    refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith
  · have : (e : ℝ) ≤ N := by exact_mod_cast heN
    linarith
