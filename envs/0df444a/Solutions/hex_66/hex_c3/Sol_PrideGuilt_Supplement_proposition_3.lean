-- Prove2me | solution 1 for PrideGuilt.Supplement.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:11:24.995281+00:00
-- url     : https://prove2.me/submissions/3305f7d3-fba7-4d25-96a2-e6a512600d4b

import Mathlib
import Definitions.hex_b5.hex_fd.Def_PrideGuilt_Standing
import Definitions.hex_b9.hex_b7.Def_PrideGuilt_profit
import Definitions.hex_e8.hex_46.Def_PrideGuilt_benchPrice
import Definitions.hex_d5.hex_18.Def_PrideGuilt_Supplement_InOmega2Zero
import Definitions.hex_b6.hex_3e.Def_PrideGuilt_Supplement_InOmega2One
import Definitions.hex_9c.hex_39.Def_PrideGuilt_Supplement_fBar

open PrideGuilt
open PrideGuilt.Supplement

open PrideGuilt

/-- **Proposition 3 (the optimum in `Ω₂`: bandwagons toward no or perfect recycling), with the
base mission's demand constraint `D ≥ 0`.**
Huang–Nguyen–Tseng–Chen–Kirshner, *Pride or Guilt?*, M&SOM 26(6) (2024), doi:10.1287/msom.2023.0721, Proposition 3, p.14 (PDF 15).

Under the standing assumptions, with `γ_P, γ_G > 0`, write `γ̃ = (1 − τ⁰)γ_P + τ⁰γ_G`.
1. On `Ω₂⁰`: the pair `(p₀, f̄)` has nonnegative demand, its profit is the greatest profit over all
   `(p, f) ∈ ℝ²` with `D(p, f) ≥ 0`, and `τ*(f̄) = 0`.
2. On `Ω₂¹`: the pair `p* = (c_u + c_r)/2 + ((b₀ + b₁)(−γ_P − τ⁰(γ_G − γ_P)) + 1 − b₁I_G)/(2b₀)`,
   `f* = c_r − γ_P − τ⁰(γ_G − γ_P)` has nonnegative demand, its profit is the greatest such profit,
   and `τ*(f*) = 1`.

**Formalization Note.** "Optimal decisions" is `IsGreatest` of the feasible profit set; no
uniqueness is claimed (none is on the page; on `Ω₂⁰` any `f` inducing `τ* = 0` is also optimal).
At `f*` the indifference rate equals `τ⁰`, the tie that Lemma 1 (ii), as encoded in the base
mission's `tauStar`, resolves to `τ* = 1`. `Ω₂⁰` is empty when `b₁ = b₀`, so the convention of
`f̄` at `b₁ = b₀` never applies. -/
theorem solution (P : Params) (hP : Standing P) (γP γG : ℝ) (hγP : 0 < γP) (hγG : 0 < γG) :
    (InOmega2Zero P γP γG →
      0 ≤ demand P γP γG (benchPrice P) (fBar P γG) ∧
      IsGreatest {π : ℝ | ∃ p f : ℝ, 0 ≤ demand P γP γG p f ∧ π = profit P γP γG p f}
        (profit P γP γG (benchPrice P) (fBar P γG)) ∧
      tauStar P γP γG (fBar P γG) = 0) ∧
    (InOmega2One P γP γG →
      0 ≤ demand P γP γG
        ((P.cu + cr P) / 2 + ((P.b0 + P.b1) * (-γP - P.τ0 * (γG - γP)) + 1 - P.b1 * P.IG) / (2 * P.b0))
        (cr P - γP - P.τ0 * (γG - γP)) ∧
      IsGreatest {π : ℝ | ∃ p f : ℝ, 0 ≤ demand P γP γG p f ∧ π = profit P γP γG p f}
        (profit P γP γG
          ((P.cu + cr P) / 2 + ((P.b0 + P.b1) * (-γP - P.τ0 * (γG - γP)) + 1 - P.b1 * P.IG) / (2 * P.b0))
          (cr P - γP - P.τ0 * (γG - γP))) ∧
      tauStar P γP γG (cr P - γP - P.τ0 * (γG - γP)) = 1) := by
        obtain ⟨hb0, hb1, hb10, hcu, hIP, hIG, hτ0, hτ1, hmk⟩ := hP
        have hb0ne : P.b0 ≠ 0 := ne_of_gt hb0
        -- multiply out the b1/b0 conditions
        have hmul : ∀ X : ℝ, X * (1 - P.b1 / P.b0) * P.b0 = X * (P.b0 - P.b1) := by
          intro X; field_simp
        have hlt : ∀ X Y : ℝ, X * (1 - P.b1 / P.b0) < Y * (1 - P.b1 / P.b0) →
            X * (P.b0 - P.b1) < Y * (P.b0 - P.b1) := by
          intro X Y h; rw [← hmul X, ← hmul Y]; exact mul_lt_mul_of_pos_right h hb0
        have hle : ∀ X Y : ℝ, X * (1 - P.b1 / P.b0) ≤ Y * (1 - P.b1 / P.b0) →
            X * (P.b0 - P.b1) ≤ Y * (P.b0 - P.b1) := by
          intro X Y h; rw [← hmul X, ← hmul Y]; exact mul_le_mul_of_nonneg_right h hb0.le
        have hlt1 : ∀ X Y : ℝ, X * (1 - P.b1 / P.b0) < Y →
            X * (P.b0 - P.b1) < Y * P.b0 := by
          intro X Y h; rw [← hmul X]; exact mul_lt_mul_of_pos_right h hb0
        have hlt2 : ∀ X Y : ℝ, Y ≤ X * (1 - P.b1 / P.b0) →
            Y * P.b0 ≤ X * (P.b0 - P.b1) := by
          intro X Y h; rw [← hmul X]; exact mul_le_mul_of_nonneg_right h hb0.le
        have hlt3 : ∀ X Y : ℝ, Y ≤ X * (1 - P.b1 / P.b0) →
            Y * P.b0 ≤ X * (P.b0 - P.b1) := hlt2
        set g := (1 - P.τ0) * γP + P.τ0 * γG with hg
        set fs := cr P - γP - P.τ0 * (γG - γP) with hfs
        have hfsg : fs = cr P - g := by rw [hfs, hg]; ring
        have hgG : γP < γG → g ≤ γG := by intro h; nlinarith
        have hgP : γP < γG → γP ≤ g := by intro h; nlinarith
        -- case analysis of tauStar
        have hcase : γP < γG → ∀ f, (tauStar P γP γG f = 0 ∧ Ubar P γP γG f = -P.IG) ∨
            (tauStar P γP γG f = 1 ∧ Ubar P γP γG f = f - cr P - P.IG ∧ fs ≤ f) := by
          intro hPG f
          have hmax : max γP γG = γG := max_eq_right hPG.le
          have hmin : min γP γG = γP := min_eq_left hPG.le
          have hng : ¬ γG < γP := not_lt.mpr hPG.le
          have hsub : γP - γG < 0 := by linarith
          unfold tauStar Ubar
          rw [hmax, hmin]
          simp only [hng, if_false]
          split_ifs with h1 h2 h3
          · left; simp [UN]
          · right; refine ⟨rfl, ?_, ?_⟩
            · simp [UR, cr]; ring
            · have := hgP hPG; linarith
          · right; refine ⟨rfl, ?_, ?_⟩
            · simp [UR, cr]; ring
            · unfold tauM at h3; rw [div_le_iff_of_neg hsub] at h3; rw [hfs]; nlinarith
          · left; simp [UN]
        -- profit bound
        have key : γP < γG → ∀ Mopt : ℝ, 1 - P.b1 * P.IG - P.b0 * P.cn ≤ Mopt →
            (∀ f, fs ≤ f → 1 - P.b1 * P.IG - P.b1 * cr P - P.b0 * P.cu - (P.b0 - P.b1) * f ≤ Mopt) →
            ∀ p f, 0 ≤ demand P γP γG p f → P.b0 * profit P γP γG p f ≤ Mopt ^ 2 / 4 := by
          intro hPG Mopt hM0 hM1 p f hD
          unfold profit unitProfit
          rcases hcase hPG f with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · unfold demand at hD ⊢
            rw [h2] at hD; rw [h1, h2]
            have e : P.b0 * ((1 - P.b0 * p + P.b1 * -P.IG) * (p - (0 * (P.cu + f) + (1 - 0) * P.cn)))
                = (1 - P.b0 * p + P.b1 * -P.IG) * ((1 - P.b1 * P.IG - P.b0 * P.cn) - (1 - P.b0 * p + P.b1 * -P.IG)) := by ring
            rw [e]
            nlinarith [mul_le_mul_of_nonneg_left hM0 hD, sq_nonneg (Mopt - 2 * (1 - P.b0 * p + P.b1 * -P.IG))]
          · unfold demand at hD ⊢
            rw [h2] at hD; rw [h1, h2]
            have hM := hM1 f h3
            have e : P.b0 * ((1 - P.b0 * p + P.b1 * (f - cr P - P.IG)) * (p - (1 * (P.cu + f) + (1 - 1) * P.cn)))
                = (1 - P.b0 * p + P.b1 * (f - cr P - P.IG)) * ((1 - P.b1 * P.IG - P.b1 * cr P - P.b0 * P.cu - (P.b0 - P.b1) * f) - (1 - P.b0 * p + P.b1 * (f - cr P - P.IG))) := by ring
            rw [e]
            nlinarith [mul_le_mul_of_nonneg_left hM hD, sq_nonneg (Mopt - 2 * (1 - P.b0 * p + P.b1 * (f - cr P - P.IG)))]
        have greatest : ∀ p0 f0 Mopt, γP < γG → 1 - P.b1 * P.IG - P.b0 * P.cn ≤ Mopt →
            (∀ f, fs ≤ f → 1 - P.b1 * P.IG - P.b1 * cr P - P.b0 * P.cu - (P.b0 - P.b1) * f ≤ Mopt) →
            0 ≤ demand P γP γG p0 f0 → P.b0 * profit P γP γG p0 f0 = Mopt ^ 2 / 4 →
            IsGreatest {π : ℝ | ∃ p f : ℝ, 0 ≤ demand P γP γG p f ∧ π = profit P γP γG p f}
              (profit P γP γG p0 f0) := by
          intro p0 f0 Mopt hPG hM0 hM1 hD0 hv
          refine ⟨⟨p0, f0, hD0, rfl⟩, ?_⟩
          rintro π ⟨p, f, hD, rfl⟩
          have := key hPG Mopt hM0 hM1 p f hD
          exact le_of_mul_le_mul_left (by rw [hv]; exact this) hb0
        have hdc : dc P = P.cn - P.cu := rfl
        constructor
        · rintro ⟨⟨hPG, hΩ⟩, h0a, h0b⟩
          have ha := hlt1 _ _ h0a
          have hb := hlt2 _ _ h0b
          have hb1lt : P.b1 < P.b0 := by
            rcases lt_or_eq_of_le hb10 with h | h
            · exact h
            · rw [h, sub_self] at ha hb; nlinarith
          have hne : P.b0 - P.b1 ≠ 0 := by linarith
          have hfB : fBar P γG < fs := by
            unfold fBar
            apply max_lt
            · unfold fP
              rw [show (dc P - P.b1 * cr P / P.b0) / (1 - P.b1 / P.b0)
                  = (P.b0 * dc P - P.b1 * cr P) / (P.b0 - P.b1) by field_simp]
              rw [div_lt_iff₀ (sub_pos.2 hb1lt), hfsg]
              nlinarith
            · unfold fM
              have : dc P - cr P + g < γG * P.b1 / P.b0 := by
                rw [lt_div_iff₀ hb0]; nlinarith [mul_le_mul_of_nonneg_right (hgG hPG) hb1]
              rw [hfsg]; linarith
          have hτU : tauStar P γP γG (fBar P γG) = 0 ∧ Ubar P γP γG (fBar P γG) = -P.IG := by
            rcases hcase hPG (fBar P γG) with h | ⟨_, _, h⟩
            · exact h
            · exact absurd h (not_le.2 hfB)
          have hD : demand P γP γG (benchPrice P) (fBar P γG) = (1 - P.b1 * P.IG - P.b0 * P.cn) / 2 := by
            unfold demand benchPrice; rw [hτU.2]; field_simp; ring
          refine ⟨by rw [hD]; linarith, ?_, hτU.1⟩
          apply greatest _ _ (1 - P.b1 * P.IG - P.b0 * P.cn) hPG le_rfl
          · intro f hf
            have := mul_le_mul_of_nonneg_left hf (sub_nonneg.2 hb10)
            rw [hfsg] at this; rw [hdc] at ha; nlinarith
          · rw [hD]; linarith
          · unfold profit unitProfit; rw [hD, hτU.1]; unfold benchPrice; field_simp; ring
        · rintro ⟨⟨hPG, hΩ⟩, h1a, h1b⟩
          have ha := hlt2 _ _ h1a
          have hb := hlt _ _ h1b
          have hmax : max γP γG = γG := max_eq_right hPG.le
          have hmin : min γP γG = γP := min_eq_left hPG.le
          have hng : ¬ γG < γP := not_lt.mpr hPG.le
          have hsub : γP - γG < 0 := by linarith
          have hτlt : P.τ0 < 1 := by
            by_contra h
            rw [le_antisymm hτ1 (not_lt.1 h)] at hb; simp at hb
          have hτs : tauStar P γP γG fs = 1 := by
            unfold tauStar
            rw [hmax, hmin]
            have h1 : ¬ fs ≤ cr P - γG := by
              rw [hfs]; nlinarith [mul_pos (sub_pos.2 hτlt) (sub_pos.2 hPG)]
            rw [if_neg h1]
            split_ifs
            · rfl
            · rfl
            · exfalso
              rename_i h4
              apply h4
              unfold tauM
              rw [show fs - cr P + γP = P.τ0 * (γP - γG) by rw [hfs]; ring,
                mul_div_cancel_right₀ _ hsub.ne]
          have hU : Ubar P γP γG fs = fs - cr P - P.IG := by
            rcases hcase hPG fs with ⟨h, _⟩ | ⟨_, h, _⟩
            · rw [hτs] at h; norm_num at h
            · exact h
          have hD : demand P γP γG
              ((P.cu + cr P) / 2 + ((P.b0 + P.b1) * (-γP - P.τ0 * (γG - γP)) + 1 - P.b1 * P.IG) / (2 * P.b0))
              fs = (1 - P.b1 * P.IG - P.b1 * cr P - P.b0 * P.cu - (P.b0 - P.b1) * fs) / 2 := by
            unfold demand; rw [hU, hfs]; field_simp; ring
          have hM0 : 1 - P.b1 * P.IG - P.b0 * P.cn ≤
              1 - P.b1 * P.IG - P.b1 * cr P - P.b0 * P.cu - (P.b0 - P.b1) * fs := by
            rw [hfsg]; rw [hdc] at ha; nlinarith
          refine ⟨by rw [hD]; linarith, ?_, hτs⟩
          refine greatest ((P.cu + cr P) / 2 + ((P.b0 + P.b1) * (-γP - P.τ0 * (γG - γP)) + 1 - P.b1 * P.IG) / (2 * P.b0)) fs _ hPG hM0 ?_ ?_ ?_
          · intro f hf
            have := mul_le_mul_of_nonneg_left hf (sub_nonneg.2 hb10)
            linarith
          · rw [hD]; linarith
          · unfold profit unitProfit; rw [hD, hτs]; rw [hfs]; field_simp; ring
