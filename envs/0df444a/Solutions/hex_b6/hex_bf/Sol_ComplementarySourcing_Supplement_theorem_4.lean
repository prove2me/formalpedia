-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:33:37.58048+00:00
-- url     : https://prove2.me/submissions/ab615caf-b06c-4636-aaf4-3e4c8df254f7

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_45.hex_d5.Def_ComplementarySourcing_Supplement_PersistentM_game
import Definitions.hex_06.hex_eb.Def_ComplementarySourcing_Supplement_PersistentS_game

open ComplementarySourcing
open ComplementarySourcing.Supplement

/-- **Theorem 4** (First-Mover Disadvantage: Persistent Market Risk, Symmetric Margins). Suppose
the second mover faces the same persistent market risk as the first mover, `ϵ` is Bernoulli on
`{0, ϵ₁ = 2ϵ₀}` with `Prob(ϵ = ϵ₁) = 0.5`, and the margins are symmetric, normalized `r = 2`,
`w = 1`. Then:
1. if `ϵ₁ ≤ ½µ`, the first-mover disadvantage is reversed;
2. if `ϵ₁ > ½µ` and `αµ ≥ 2`, it is reversed;
3. if `ϵ₁ > ½µ` and `√2 ≤ αµ < 2`, it is reversed if `½µ < ϵ₁ < µ(4 − αµ)/(2 − αµ)²` and
   preserved if `ϵ₁ ≥ µ(4 − αµ)/(2 − αµ)²`.
"Reversed" is `π^M_m > π^S_m ∧ π^S_s > π^M_s`, "preserved" `π^M_m ≤ π^S_m ∧ π^S_s ≤ π^M_s`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), Theorem 4, pp.20–21 (PDF 20–21); proof pp.A12–A13 (PDF 40–41).

**Formalization Note.** The page's normalization `r = 2`, `w = 1` (equal margins `w = r − w`) is
written in: the games are taken at `r = 2`, `w = 1`, law `ϵ = ![ϵ₁, 0]`, `p = ![½, ½]`. The conclusion
holds for every equilibrium of each model. `0 < ϵ₁` is the reading of the two-point support
(`ϵ₀ > 0`): at `ϵ₁ = 0` every profit is `0` and part 1 fails. -/
theorem solution {μ α ε₁ xM xS : ℝ} {sM sS : ℝ → Unit → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hε₁ : 0 < ε₁)
    (hM : (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).IsEquilibrium sM xM)
    (hS : (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).IsEquilibrium sS xS) :
    (ε₁ ≤ 1 / 2 * μ →
      (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) >
          (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
            (sS xS ()) ∧
        (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) >
          (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
            (sM xM ())) ∧
    (1 / 2 * μ < ε₁ → 2 ≤ α * μ →
      (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) >
          (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
            (sS xS ()) ∧
        (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) >
          (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
            (sM xM ())) ∧
    (1 / 2 * μ < ε₁ → Real.sqrt 2 ≤ α * μ → α * μ < 2 →
      (ε₁ < μ * (4 - α * μ) / (2 - α * μ) ^ 2 →
        (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) >
            (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
              (sS xS ()) ∧
          (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) >
            (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
              (sM xM ())) ∧
      (μ * (4 - α * μ) / (2 - α * μ) ^ 2 ≤ ε₁ →
        (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) ≤
            (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xS ()
              (sS xS ()) ∧
          (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xS (sS xS) ≤
            (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM ()
              (sM xM ()))) := by
                have alg2 : ∀ x : ℝ, 0 ≤ x → 2 ≤ α*μ → x^2 < (1/2*μ*(1+α*x))^2 := by
                  intro x hx h2
                  have h := mul_le_mul_of_nonneg_right h2 hx
                  have hlt : x < 1/2*μ*(1+α*x) := by linarith
                  exact pow_lt_pow_left₀ hlt hx two_ne_zero
                have alg3 : ∀ x : ℝ, 0 ≤ x → 0 < α*μ → α*μ < 2 → x + 1/2*μ*(1+α*x)^2 = ε₁ →
                    (ε₁ < μ * (4 - α * μ) / (2 - α * μ) ^ 2 → x^2 < (1/2*μ*(1+α*x))^2) ∧
                    (μ * (4 - α * μ) / (2 - α * μ) ^ 2 ≤ ε₁ → (1/2*μ*(1+α*x))^2 ≤ x^2) := by
                  intro xM hxM0 hαμ h3 gM
                  have hαp : 0 < α := by
                    rcases hα.lt_or_eq with h | h
                    · exact h
                    · rw [← h] at hαμ; simp at hαμ
                  have ht : 0 < 2 - α*μ := by linarith
                  have hc0 : 0 ≤ 1/2*μ*(1+α*xM) := by positivity
                  have hε : ε₁ * (2 - α*μ)^2 = xM*(2-α*μ)^2 + 1/2*μ*((2-α*μ) + α*(xM*(2-α*μ)))^2 := by
                    rw [← gM]; ring
                  have hequiv : xM < 1/2*μ*(1+α*xM) ↔ xM*(2-α*μ) < μ := by
                    have e : μ - xM*(2-α*μ) = 2*(1/2*μ*(1+α*xM) - xM) := by ring
                    constructor <;> intro h <;> linarith
                  have hhalf : 0 < 1/2*μ := by linarith
                  constructor
                  · intro h4
                    rw [lt_div_iff₀ (by positivity)] at h4
                    have hlt : xM < 1/2*μ*(1+α*xM) := by
                      rw [hequiv]
                      by_contra hc
                      push Not at hc
                      have hA1 := mul_le_mul_of_nonneg_left hc hα
                      have hA : 2 ≤ (2-α*μ) + α*(xM*(2-α*μ)) := by linarith
                      have hA2 := pow_le_pow_left₀ (by norm_num) hA 2
                      have hA3 := mul_le_mul_of_nonneg_left hA2 hhalf.le
                      have hB := mul_le_mul_of_nonneg_right hc ht.le
                      linarith
                    exact pow_lt_pow_left₀ hlt hxM0 two_ne_zero
                  · intro h4
                    rw [div_le_iff₀ (by positivity)] at h4
                    have hge : 1/2*μ*(1+α*xM) ≤ xM := by
                      by_contra hc
                      push Not at hc
                      have hc' := hequiv.mp hc
                      have hA0 : 0 ≤ (2-α*μ) + α*(xM*(2-α*μ)) := by positivity
                      have hA1 := mul_lt_mul_of_pos_left hc' hαp
                      have hA : (2-α*μ) + α*(xM*(2-α*μ)) < 2 := by linarith
                      have hA2 := pow_lt_pow_left₀ hA hA0 two_ne_zero
                      have hA3 := mul_lt_mul_of_pos_left hA2 hhalf
                      have hB := mul_lt_mul_of_pos_right hc' ht
                      linarith
                    exact pow_le_pow_left₀ hc0 hge 2
                have key : ∀ (Lf Ff : ℝ → ℝ → ℝ),
                    (∀ x y, 0 ≤ x → 0 ≤ y → Lf x y = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*x^2) →
                    (∀ x y, 0 ≤ x → 0 ≤ y → Ff x y = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*y^2) →
                    ∀ (s : ℝ → ℝ) (x : ℝ), 0 ≤ x →
                    (∀ a, 0 ≤ a → 0 ≤ s a ∧ ∀ y, 0 ≤ y → Ff a y ≤ Ff a (s a)) →
                    (∀ a, 0 ≤ a → Lf a (s a) ≤ Lf x (s x)) →
                    (ε₁ ≤ 1/2*μ → Lf x (s x) = 1/2*μ*ε₁ ∧ Ff x (s x) < 1/2*μ*ε₁) ∧
                    (1/2*μ < ε₁ → 2 ≤ (α*μ)^2 → x + 1/2*μ*(1+α*x)^2 = ε₁ ∧
                      Lf x (s x) = 1/2*μ*ε₁ - 1/2*x^2 ∧
                      Ff x (s x) = 1/2*μ*ε₁ - 1/2*(1/2*μ*(1+α*x))^2) := by
                    clear hM hS alg2 alg3
                    intro Lf Ff hL hF s x hx hs heq
                    set k := 1/2*μ with hk
                    have hk0 : 0 < k := by rw [hk]; linarith
                    have BRA : ∀ a, 0 ≤ a → a + k*(1+α*a)^2 ≤ ε₁ → s a = k*(1+α*a) := by
                      intro a ha hg
                      have hc : 0 ≤ k*(1+α*a) := by positivity
                      have h := (hs a ha).2 _ hc
                      have hsa := (hs a ha).1
                      rw [hF a _ ha hc, hF a _ ha hsa] at h
                      have e1 : a + k*(1+α*a) + α*a*(k*(1+α*a)) = a + k*(1+α*a)^2 := by ring
                      rw [e1, min_eq_left hg] at h
                      have h2 : min (a + s a + α * a * s a) ε₁ ≤ a + s a + α * a * s a := min_le_left _ _
                      have h2' := mul_le_mul_of_nonneg_left h2 hk0.le
                      have h3 : (s a - k*(1+α*a))^2 ≤ 0 := by linarith
                      have h4 : (s a - k*(1+α*a))^2 = 0 := le_antisymm h3 (sq_nonneg _)
                      have : s a - k*(1+α*a) = 0 := pow_eq_zero_iff two_ne_zero |>.mp h4
                      linarith
                    constructor
                    · intro h1
                      have hs0 := (hs 0 le_rfl).1
                      have hge : ε₁ ≤ s 0 := by
                        by_contra hlt
                        push Not at hlt
                        have h := (hs 0 le_rfl).2 ε₁ hε₁.le
                        rw [hF 0 _ le_rfl hε₁.le, hF 0 _ le_rfl hs0] at h
                        simp only [zero_add, mul_zero, zero_mul, add_zero, min_self] at h
                        rw [min_eq_left hlt.le] at h
                        have hp := mul_pos (sub_pos.mpr hlt) (show 0 < k - 1/2*(ε₁ + s 0) by linarith)
                        linarith
                      have hL0 : Lf 0 (s 0) = k*ε₁ := by
                        rw [hL 0 _ le_rfl hs0]
                        simp only [zero_add, mul_zero, zero_mul, add_zero]
                        rw [min_eq_right hge]; ring
                      have h := heq 0 le_rfl
                      rw [hL0, hL x _ hx (hs x hx).1] at h
                      have hm := min_le_right (x + s x + α * x * s x) ε₁
                      have hm' := mul_le_mul_of_nonneg_left hm hk0.le
                      have hx2 : x^2 ≤ 0 := by linarith
                      have hx0 : x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hx2 (sq_nonneg x))
                      subst hx0
                      refine ⟨hL0, ?_⟩
                      rw [hF 0 _ le_rfl hs0]
                      simp only [zero_add, mul_zero, zero_mul, add_zero]
                      rw [min_eq_right hge]
                      have := pow_pos (lt_of_lt_of_le hε₁ hge) 2
                      linarith
                    · intro h1 h2
                      have hka : 1 ≤ 2*k^2*α^2 := by
                        have : (α*μ)^2 = 4*k^2*α^2 := by rw [hk]; ring
                        linarith
                      -- existence of root
                      obtain ⟨xb, hxb, hgxb⟩ : ∃ xb ∈ Set.Icc (0:ℝ) ε₁, xb + k*(1+α*xb)^2 = ε₁ := by
                        have hcont : ContinuousOn (fun t : ℝ => t + k*(1+α*t)^2) (Set.Icc 0 ε₁) := by
                          fun_prop
                        have := intermediate_value_Icc hε₁.le hcont
                        have hmem : ε₁ ∈ Set.Icc ((fun t : ℝ => t + k*(1+α*t)^2) 0)
                            ((fun t : ℝ => t + k*(1+α*t)^2) ε₁) := by
                          simp only [mul_zero, add_zero, one_pow, mul_one, zero_add]
                          constructor
                          · linarith
                          · have := mul_nonneg hk0.le (sq_nonneg (1+α*ε₁))
                            linarith
                        exact this hmem
                      have hxb0 : 0 ≤ xb := hxb.1
                      have hsxb := BRA xb hxb0 hgxb.le
                      have hLxb : Lf xb (s xb) = k*ε₁ - 1/2*xb^2 := by
                        rw [hL xb _ hxb0 (hs xb hxb0).1, hsxb]
                        have e1 : xb + k*(1+α*xb) + α*xb*(k*(1+α*xb)) = xb + k*(1+α*xb)^2 := by ring
                        rw [e1, hgxb, min_self]
                      have hcmp := heq xb hxb0
                      rw [hLxb] at hcmp
                      have hxeq : x = xb := by
                        rcases lt_trichotomy x xb with hlt | heq' | hgt
                        · exfalso
                          have hgx : x + k*(1+α*x)^2 < ε₁ := by
                            rw [← hgxb]
                            have e : (xb + k*(1+α*xb)^2) - (x + k*(1+α*x)^2) = (xb - x)*(1 + k*α*(2 + α*(x+xb))) := by ring
                            have : 0 < (xb - x)*(1 + k*α*(2 + α*(x+xb))) := mul_pos (sub_pos.mpr hlt) (by positivity)
                            linarith
                          have hsx := BRA x hx hgx.le
                          rw [hL x _ hx (hs x hx).1, hsx] at hcmp
                          have e1 : x + k*(1+α*x) + α*x*(k*(1+α*x)) = x + k*(1+α*x)^2 := by ring
                          rw [e1, min_eq_left hgx.le] at hcmp
                          rw [← hgxb] at hcmp
                          have hd := sub_pos.mpr hlt
                          have hfac : 0 < k + 2*k^2*α + (k^2*α^2 - 1/2)*(x+xb) := by
                            have h01 : 0 ≤ (k^2*α^2 - 1/2)*(x+xb) := mul_nonneg (by linarith) (by linarith)
                            have h02 : 0 ≤ 2*k^2*α := by positivity
                            linarith
                          have hprod := mul_pos hd hfac
                          have eid : k * (xb + k*(1+α*xb)^2) - 1/2*xb^2 - (k*(x + k*(1+α*x)^2) - 1/2*x^2)
                              = (xb - x) * (k + 2*k^2*α + (k^2*α^2 - 1/2)*(x+xb)) := by ring
                          linarith
                        · exact heq'
                        · exfalso
                          rw [hL x _ hx (hs x hx).1] at hcmp
                          have hm := min_le_right (x + s x + α * x * s x) ε₁
                          have hm' := mul_le_mul_of_nonneg_left hm hk0.le
                          have := pow_lt_pow_left₀ hgt hxb0 two_ne_zero
                          linarith
                      subst hxeq
                      refine ⟨hgxb, hLxb, ?_⟩
                      rw [hF x _ hx (hs x hx).1, hsxb]
                      have e1 : x + k*(1+α*x) + α*x*(k*(1+α*x)) = x + k*(1+α*x)^2 := by ring
                      rw [e1, hgxb, min_self]
                have hLM : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
                    (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff x (fun _ => y) = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*x^2 := by
                  intro x y hx hy
                  have hu : 0 ≤ x + y + α*x*y := by positivity
                  simp [Supplement.PersistentM.game, demand, Fin.sum_univ_two, min_eq_right hu]
                  ring
                have hFM : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
                    (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff x () y = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*y^2 := by
                  intro x y hx hy
                  have hu : 0 ≤ x + y + α*x*y := by positivity
                  simp [Supplement.PersistentM.game, demand, Fin.sum_univ_two, min_eq_right hu]
                  ring
                have hLS : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
                    (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff x (fun _ => y) = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*x^2 := by
                  intro x y hx hy
                  have hu : 0 ≤ y + x + α*y*x := by positivity
                  have he : y + x + α*y*x = x + y + α*x*y := by ring
                  simp [Supplement.PersistentS.game, demand, Fin.sum_univ_two, min_eq_right hu]
                  rw [he]; ring
                have hFS : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
                    (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff x () y = 1/2*μ * min (x + y + α*x*y) ε₁ - 1/2*y^2 := by
                  intro x y hx hy
                  have hu : 0 ≤ y + x + α*y*x := by positivity
                  have he : y + x + α*y*x = x + y + α*x*y := by ring
                  simp [Supplement.PersistentS.game, demand, Fin.sum_univ_two, min_eq_right hu]
                  rw [he]; ring
                have kM := key (fun x y => (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff x (fun _ => y))
                  (fun x y => (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff x () y) hLM hFM (fun a => sM a ()) xM hM.2.1
                  (fun a ha => ⟨(hM.1 a ha () trivial).1, fun y hy => (hM.1 a ha () trivial).2 y hy⟩)
                  (fun a ha => hM.2.2 a ha)
                have kS := key (fun x y => (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff x (fun _ => y))
                  (fun x y => (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff x () y) hLS hFS (fun a => sS a ()) xS hS.2.1
                  (fun a ha => ⟨(hS.1 a ha () trivial).1, fun y hy => (hS.1 a ha () trivial).2 y hy⟩)
                  (fun a ha => hS.2.2 a ha)
                try simp only at kM kS
                clear key hLM hFM hLS hFS
                obtain ⟨k1M, k2M⟩ := kM
                obtain ⟨k1S, k2S⟩ := kS
                have hxM0 : 0 ≤ xM := hM.2.1
                have hxS0 : 0 ≤ xS := hS.2.1
                have huniq : xM + 1/2*μ*(1+α*xM)^2 = ε₁ → xS + 1/2*μ*(1+α*xS)^2 = ε₁ → xM = xS := by
                  intro h1 h2
                  have e : (xM + 1/2*μ*(1+α*xM)^2) - (xS + 1/2*μ*(1+α*xS)^2)
                      = (xM - xS)*(1 + 1/2*μ*α*(2 + α*(xM+xS))) := by ring
                  have hp : 0 < 1 + 1/2*μ*α*(2 + α*(xM+xS)) := by positivity
                  have : (xM - xS)*(1 + 1/2*μ*α*(2 + α*(xM+xS))) = 0 := by linarith
                  rcases mul_eq_zero.mp this with h | h
                  · linarith
                  · linarith
                refine ⟨?_, ?_, ?_⟩
                · intro h1
                  obtain ⟨aM, bM⟩ := k1M h1
                  obtain ⟨aS, bS⟩ := k1S h1
                  exact ⟨by rw [aM]; exact bS, by rw [aS]; exact bM⟩
                · intro h1 h2
                  have h2' : 2 ≤ (α*μ)^2 := by
                    have := mul_le_mul h2 h2 (by norm_num) (by linarith)
                    calc (2:ℝ) ≤ 2*2 := by norm_num
                      _ ≤ (α*μ)*(α*μ) := this
                      _ = (α*μ)^2 := by ring
                  obtain ⟨gM, aM, bM⟩ := k2M h1 h2'
                  obtain ⟨gS, aS, bS⟩ := k2S h1 h2'
                  have hxx := huniq gM gS
                  subst hxx
                  have hsq := alg2 xM hxM0 h2
                  constructor
                  · show (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) > (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sS xM ())
                    rw [show sM xM = fun _ => sM xM () from rfl, aM, bS]; linarith
                  · show (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sS xM) > (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sM xM ())
                    rw [show sS xM = fun _ => sS xM () from rfl, aS, bM]; linarith
                · intro h1 h2 h3
                  have h2' : 2 ≤ (α*μ)^2 := by
                    have e := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
                    have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2 2
                    linarith
                  obtain ⟨gM, aM, bM⟩ := k2M h1 h2'
                  obtain ⟨gS, aS, bS⟩ := k2S h1 h2'
                  have hxx := huniq gM gS
                  subst hxx
                  have hαμ : 0 < α*μ := lt_of_lt_of_le (by positivity) h2
                  obtain ⟨a3, b3⟩ := alg3 xM hxM0 hαμ h3 gM
                  constructor
                  · intro h4
                    have hsq := a3 h4
                    constructor
                    · show (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) > (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sS xM ())
                      rw [show sM xM = fun _ => sM xM () from rfl, aM, bS]; linarith
                    · show (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sS xM) > (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sM xM ())
                      rw [show sS xM = fun _ => sS xM () from rfl, aS, bM]; linarith
                  · intro h4
                    have hsq := b3 h4
                    constructor
                    · show (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sM xM) ≤ (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sS xM ())
                      rw [show sM xM = fun _ => sM xM () from rfl, aM, bS]; linarith
                    · show (Supplement.PersistentS.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).leaderPayoff xM (sS xM) ≤ (Supplement.PersistentM.game μ α 2 1 ![ε₁, 0] ![1 / 2, 1 / 2]).followerPayoff xM () (sM xM ())
                      rw [show sS xM = fun _ => sS xM () from rfl, aS, bM]; linarith
