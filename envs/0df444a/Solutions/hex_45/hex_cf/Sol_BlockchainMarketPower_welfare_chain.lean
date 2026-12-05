-- Prove2me | solution 1 for BlockchainMarketPower.welfare_chain
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:48:42.523538+00:00
-- url     : https://prove2.me/submissions/2bad8b06-d18a-4712-ba09-2e26e08d7134

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

open BlockchainMarketPower

theorem fsc_aux (P γ' : ℝ) (hγ₀ : 0 < γ') (hγ₁ : γ' < 1) (hP₀ : 0 < P) (hP₁ : P ≤ 1) :
    (∀ Ψ : ℝ, deriv (deriv (fun ψ => f P ψ γ')) Ψ =
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P)) ∧
      (∀ Ψ ∈ Set.Icc 0 P,
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4) ∧
      -1 + 3 * γ' / 4 < 0 ∧
      StrictConcaveOn ℝ (Set.Icc 0 P) (fun Ψ => f P Ψ γ') := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun ψ => f P ψ γ')
      (-P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x) x := by
    intro x
    have h : (fun ψ => f P ψ γ') = fun ψ => 1 / 2 * (P - ψ) * ψ - γ' / 8 * (P - ψ) ^ 2 * ψ * (1 - ψ) :=
      rfl
    rw [h]
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).mul ((hasDerivAt_const x P).sub (hasDerivAt_id x))).mul
      (hasDerivAt_id x)).sub ((((hasDerivAt_const x (γ' / 8)).mul
        (((hasDerivAt_const x P).sub (hasDerivAt_id x)).pow 2)).mul (hasDerivAt_id x)).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    push_cast
    ring
  have hd1 : deriv (fun ψ => f P ψ γ') = fun x =>
      -P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x := by
    funext x; exact (h1 x).deriv
  have h2 : ∀ x : ℝ, deriv (deriv (fun ψ => f P ψ γ')) x =
      -1 + γ' / 4 * (6 * x ^ 2 - (6 * P + 3) * x + (P + 2) * P) := by
    intro x
    rw [hd1]
    have := ((((hasDerivAt_pow 3 x).const_mul (γ' / 2)).const_add (-P ^ 2 * γ' / 8 + P / 2)).add
      ((hasDerivAt_pow 2 x).const_mul (-3 * P * γ' / 4 - 3 * γ' / 8))).add
      ((hasDerivAt_id' x).const_mul (P ^ 2 * γ' / 4 + P * γ' / 2 - 1))
    refine this.deriv.trans ?_
    push_cast
    ring
  have hb : ∀ Ψ ∈ Set.Icc 0 P,
      -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4 := by
    rintro Ψ ⟨h0, hP⟩
    have hq : 6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P ≤ 3 := by nlinarith
    nlinarith
  have hneg : -1 + 3 * γ' / 4 < 0 := by linarith
  refine ⟨h2, hb, hneg, ?_⟩
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 P)
  · exact (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h2 x]
    linarith [hb x (Set.Ioo_subset_Icc_self hx)]

theorem psi_star_aux (γ P : ℝ) (n : ℕ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hn : 1 ≤ n) (hP₀ : 0 < P)
    (hP₁ : P ≤ 1) :
    (∀ Ψ : ℝ, HasDerivAt (fun ψ => f P ψ (γ / (n : ℝ))) (Lam γ Ψ P n) Ψ) ∧
      ∃ Ψs ∈ Set.Ioo 0 P,
        0 < f P Ψs (γ / (n : ℝ)) ∧
        (∀ Ψ ∈ Set.Icc 0 P, Ψ ≠ Ψs → f P Ψ (γ / (n : ℝ)) < f P Ψs (γ / (n : ℝ))) ∧
        ∀ Ψ ∈ Set.Ioo 0 P, Lam γ Ψ P n = 0 ↔ Ψ = Ψs := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg0 : 0 < γ / (n : ℝ) := div_pos hγ₀ (by linarith)
  have hg1 : γ / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hL : ∀ Ψ : ℝ, HasDerivAt (fun ψ => f P ψ (γ / (n : ℝ))) (Lam γ Ψ P n) Ψ := by
    intro x
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).mul ((hasDerivAt_const x P).sub (hasDerivAt_id x))).mul
      (hasDerivAt_id x)).sub ((((hasDerivAt_const x (γ / (n : ℝ) / 8)).mul
        (((hasDerivAt_const x P).sub (hasDerivAt_id x)).pow 2)).mul (hasDerivAt_id x)).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    unfold Lam
    push_cast
    field_simp
    ring
  obtain ⟨h2, hb, -, -⟩ := fsc_aux P (γ / (n : ℝ)) hg0 hg1 hP₀ hP₁
  have hdL : deriv (fun ψ => f P ψ (γ / (n : ℝ))) = fun x => Lam γ x P n :=
    funext fun x => (hL x).deriv
  have hanti : StrictAntiOn (fun x => Lam γ x P n) (Set.Icc 0 P) := by
    rw [← hdL]
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 P)
    · rw [hdL]; unfold Lam; fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      rw [h2 x]
      linarith [hb x (Set.Ioo_subset_Icc_self hx)]
  have hcont : Continuous (fun ψ => f P ψ (γ / (n : ℝ))) :=
    continuous_iff_continuousAt.2 fun x => (hL x).continuousAt
  obtain ⟨Ψs, hΨs, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hP₀.le) hcont.continuousOn
  have hpos : ∀ Ψ ∈ Set.Ioo 0 P, 0 < f P Ψ (γ / (n : ℝ)) := by
    rintro x ⟨h0, h1⟩
    have e : f P x (γ / (n : ℝ)) =
        (P - x) * x * (1 / 2 - γ / (n : ℝ) / 8 * ((P - x) * (1 - x))) := by unfold f; ring
    rw [e]
    have hpr : 0 < (P - x) * (1 - x) := mul_pos (by linarith) (by linarith)
    have hpr1 : (P - x) * (1 - x) < 1 := by nlinarith
    have : γ / (n : ℝ) * ((P - x) * (1 - x)) < 1 := by nlinarith
    exact mul_pos (mul_pos (by linarith) h0) (by linarith)
  have hf0 : f P 0 (γ / (n : ℝ)) = 0 := by unfold f; ring
  have hfP : f P P (γ / (n : ℝ)) = 0 := by unfold f; ring
  have hmid : 0 < f P Ψs (γ / (n : ℝ)) :=
    lt_of_lt_of_le (hpos (P / 2) ⟨by linarith, by linarith⟩)
      (hmax ⟨by linarith, by linarith⟩)
  have hint : ∀ Ψ ∈ Set.Icc 0 P, f P Ψ (γ / (n : ℝ)) = f P Ψs (γ / (n : ℝ)) →
      Ψ ∈ Set.Ioo 0 P := by
    rintro x ⟨h0, h1⟩ hx
    refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · rintro rfl; rw [hf0] at hx; linarith
    · rintro rfl; rw [hfP] at hx; linarith
  have hΨsI := hint Ψs hΨs rfl
  have hcrit : ∀ Ψ ∈ Set.Ioo 0 P, f P Ψ (γ / (n : ℝ)) = f P Ψs (γ / (n : ℝ)) →
      Lam γ Ψ P n = 0 := by
    intro x hx he
    have hloc : IsLocalMax (fun ψ => f P ψ (γ / (n : ℝ))) x := by
      refine IsMaxOn.isLocalMax (s := Set.Icc 0 P) ?_ (Icc_mem_nhds hx.1 hx.2)
      intro y hy
      show f P y (γ / (n : ℝ)) ≤ f P x (γ / (n : ℝ))
      rw [he]; exact hmax hy
    exact hloc.hasDerivAt_eq_zero (hL x)
  have hL0 := hcrit Ψs hΨsI rfl
  refine ⟨hL, Ψs, hΨsI, hmid, ?_, ?_⟩
  · intro x hx hne
    rcases (show f P x (γ / (n : ℝ)) ≤ f P Ψs (γ / (n : ℝ)) from hmax hx).lt_or_eq with h | h
    · exact h
    · exact absurd (hanti.injOn (Set.Ioo_subset_Icc_self (hint x hx h)) hΨs
        (by rw [hcrit x (hint x hx h) h, hL0])) hne
  · intro x hx
    constructor
    · intro h0
      exact hanti.injOn (Set.Ioo_subset_Icc_self hx) hΨs (by rw [h0, hL0])
    · rintro rfl; exact hL0

theorem solution {N : ℕ} (p : Params N) (ΨNB ΨB : ℝ)
    (hNB : IsInteriorRoot p.γ 1 (p.priceStar .NB) ΨNB)
    (hB : IsInteriorRoot p.γ N (p.priceStar .B) ΨB) :
    f (p.priceStar .NB) ΨNB p.γ < f (p.priceStar .B) ΨNB p.γ ∧
      f (p.priceStar .B) ΨNB p.γ ≤ f (p.priceStar .B) ΨNB (p.γ / (N : ℝ)) ∧
      f (p.priceStar .B) ΨNB (p.γ / (N : ℝ)) ≤ f (p.priceStar .B) ΨB (p.γ / (N : ℝ)) := by
  obtain ⟨h0, h1, -⟩ := hNB
  obtain ⟨g0, g1, g2⟩ := hB
  have ha1 := p.half_lt_α
  have ha2 := p.α_lt_one
  have hd0 := p.δ_pos
  have hd1 := p.δ_le_one
  have hg0 := p.γ_pos
  have hg1 := p.γ_lt_one
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast p.N_pos
  simp only [Params.priceStar, Params.accuracy] at *
  set PN := 2 * p.α - 1 with hPN
  set PB := 2 * (p.α + p.δ * (1 - p.α)) - 1 with hPB
  have hPNB : PN < PB := by
    have : 0 < p.δ * (1 - p.α) := mul_pos hd0 (by linarith)
    linarith
  have hPB1 : PB ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have key : f PB ΨNB p.γ - f PN ΨNB p.γ =
        (PB - PN) * ΨNB / 2 * (1 - p.γ / 4 * (1 - ΨNB) * (PB + PN - 2 * ΨNB)) := by
      unfold f; ring
    have hb : (1 - ΨNB) * (PB + PN - 2 * ΨNB) ≤ 2 := by nlinarith
    have hc : 0 < 1 - p.γ / 4 * (1 - ΨNB) * (PB + PN - 2 * ΨNB) := by
      have : 0 ≤ (1 - ΨNB) * (PB + PN - 2 * ΨNB) := by nlinarith
      nlinarith
    have : 0 < (PB - PN) * ΨNB / 2 * (1 - p.γ / 4 * (1 - ΨNB) * (PB + PN - 2 * ΨNB)) :=
      mul_pos (by positivity) hc
    linarith
  · have key : f PB ΨNB (p.γ / N) - f PB ΨNB p.γ =
        (p.γ - p.γ / N) / 8 * ((PB - ΨNB) ^ 2 * ΨNB * (1 - ΨNB)) := by
      unfold f; ring
    have h3 : p.γ / N ≤ p.γ := div_le_self hg0.le hN
    have : 0 ≤ (p.γ - p.γ / N) / 8 * ((PB - ΨNB) ^ 2 * ΨNB * (1 - ΨNB)) := by
      apply mul_nonneg (by linarith)
      apply mul_nonneg (mul_nonneg (sq_nonneg _) h0.le) (by linarith)
    linarith
  · obtain ⟨-, Ψs, hs, -, hmax, hroot⟩ :=
      psi_star_aux p.γ PB N hg0 hg1 (by exact_mod_cast p.N_pos) (by linarith) hPB1
    have hBs : ΨB = Ψs := (hroot ΨB ⟨g0, g1⟩).1 g2
    subst hBs
    by_cases hc : ΨNB = ΨB
    · rw [hc]
    · exact (hmax ΨNB ⟨h0.le, by linarith⟩ hc).le
