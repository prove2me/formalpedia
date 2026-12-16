-- Prove2me | solution 1 for Chemotaxis.Paper3.weightedRectangleVectorField_le_strong3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:48:24.000881+00:00
-- url     : https://prove2.me/submissions/bd58ea5d-b0ff-4bb6-b935-63dce378d85f

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- If two positive numbers straddle one, their real-power gap is monotone in
the nonnegative exponent. -/
theorem rpow_gap_mono_exponent_of_straddles_one
    {L U q r : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hqr : q ≤ r) :
    U ^ q - L ^ q ≤ U ^ r - L ^ r := by
  have hU := Real.rpow_le_rpow_of_exponent_le h1U hqr
  have hLo := Real.rpow_le_rpow_of_exponent_ge hL hL1 hqr
  linarith
/-- The square of a power gap across one is bounded by the gap at twice the
exponent. -/
theorem sq_rpow_gap_le_rpow_gap_two_mul_of_straddles_one
    {L U q : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hq : 0 ≤ q) :
    (U ^ q - L ^ q) ^ 2 ≤ U ^ (2 * q) - L ^ (2 * q) := by
  have hUq : 1 ≤ U ^ q := Real.one_le_rpow h1U hq
  have hLq0 : 0 ≤ L ^ q := Real.rpow_nonneg hL.le _
  have hLqUq : L ^ q ≤ U ^ q := by
    exact Real.rpow_le_rpow hL.le (hL1.trans h1U) hq
  have hbasic : (U ^ q - L ^ q) ^ 2 ≤ (U ^ q) ^ 2 - (L ^ q) ^ 2 := by
    nlinarith [mul_nonneg hLq0 (sub_nonneg.mpr hLqUq)]
  have hUtwo : U ^ (2 * q) = (U ^ q) ^ 2 := by
    calc
      U ^ (2 * q) = U ^ (q * 2) := by ring_nf
      _ = (U ^ q) ^ (2 : ℝ) :=
        Real.rpow_mul (zero_le_one.trans h1U) q 2
      _ = (U ^ q) ^ 2 := Real.rpow_two _
  have hLtwo : L ^ (2 * q) = (L ^ q) ^ 2 := by
    calc
      L ^ (2 * q) = L ^ (q * 2) := by ring_nf
      _ = (L ^ q) ^ (2 : ℝ) := Real.rpow_mul hL.le q 2
      _ = (L ^ q) ^ 2 := Real.rpow_two _
  rwa [hUtwo, hLtwo]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Scalar absorption: multiplying a straddling power gap by `X^s` is dominated
by the gap at the raised exponent.  This is the core `m > 1` inequality. -/
theorem rpow_mul_gap_le_gap_add
    {L U s a : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (h1U : 1 ≤ U)
    (hs : 0 ≤ s) (ha : 0 ≤ a) :
    U ^ s * (U ^ a - L ^ a) ≤ U ^ (a + s) - L ^ (a + s) := by
  have _ := ha
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h1U
  have hUadd : U ^ (a + s) = U ^ a * U ^ s := by
    rw [Real.rpow_add hU]
  have hLadd : L ^ (a + s) = L ^ a * L ^ s := by
    rw [Real.rpow_add hL]
  have hLsUs : L ^ s ≤ U ^ s :=
    Real.rpow_le_rpow hL.le (hL1.trans h1U) hs
  have hLa : 0 ≤ L ^ a := Real.rpow_nonneg hL.le _
  have hkey : 0 ≤ L ^ a * (U ^ s - L ^ s) :=
    mul_nonneg hLa (sub_nonneg.mpr hLsUs)
  rw [hUadd, hLadd]
  nlinarith
/-- The squared gap can be absorbed at exponent `2 * a + s`, then
compared with the target power on an interval straddling one. -/
 theorem rpow_mul_sq_gap_le_gap
    {X Y s a α : ℝ}
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hX1 : 1 ≤ X)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hrel : 2 * a + s ≤ α) :
    X ^ s * (X ^ a - Y ^ a) ^ 2 ≤ X ^ α - Y ^ α := by
  have hX : 0 ≤ X := zero_le_one.trans hX1
  calc
    X ^ s * (X ^ a - Y ^ a) ^ 2 ≤ X ^ s * (X ^ (2 * a) - Y ^ (2 * a)) :=
      mul_le_mul_of_nonneg_left
        (sq_rpow_gap_le_rpow_gap_two_mul_of_straddles_one hY hY1 hX1 ha)
        (Real.rpow_nonneg hX _)
    _ ≤ X ^ (2 * a + s) - Y ^ (2 * a + s) :=
      rpow_mul_gap_le_gap_add hY hY1 hX1 hs (mul_nonneg zero_le_two ha)
    _ ≤ X ^ α - Y ^ α := rpow_gap_mono_exponent_of_straddles_one hY hY1 hX1 hrel
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    (p : CM2Params) (hm : 1 ≤ p.m) (hγ : 1 ≤ p.γ)
    (hrel : p.α + 1 ≥ p.m + p.γ + (if p.β = 0 then 0 else p.γ))
    {q uStar vStar M0 C U L : ℝ}
    (hχweightpos : 0 < p.χ₀ * q) (huStar : 0 < uStar) (hLpos : 0 < L)
    (hLu : L ≤ uStar) (huU : uStar ≤ U)
    (hbuα : p.b * uStar ^ p.α = p.a)
    (hM0sq : M0 ^ 2 = p.μ * C ^ 2) (hvrel : p.μ * vStar = p.ν * uStar ^ p.γ) :
    p.χ₀ * q * p.ν * (U ^ p.γ - L ^ p.γ) *
          (U ^ (p.m - 1) + L ^ (p.m - 1)) +
        p.χ₀ * q * p.β * U ^ (p.m - 1) *
          (C * (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 -
        p.b * (U ^ p.α - L ^ p.α) ≤
      -(p.a - (p.χ₀ * q) * p.ν * uStar ^ (p.m + p.γ - 1) *
          (2 + p.β * vStar * M0 ^ 2)) * ((U / uStar) ^ p.α - (L / uStar) ^ p.α) := by
  set X := U / uStar with hXDef
  set Y := L / uStar with hYDef
  set Gγ := X ^ p.γ - Y ^ p.γ with hGγDef
  set Gα := X ^ p.α - Y ^ p.α with hGαDef
  have hY : 0 < Y := div_pos hLpos huStar
  have hY1 : Y ≤ 1 := (div_le_one huStar).2 hLu
  have hX1 : 1 ≤ X := (one_le_div huStar).2 huU
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hγ_nonneg : 0 ≤ p.γ := hγ.trans' zero_le_one
  have hm1 : 0 ≤ p.m - 1 := by linarith
  have hGγ : 0 ≤ Gγ := by
    rw [hGγDef]
    exact sub_nonneg.mpr (Real.rpow_le_rpow hY.le (hY1.trans hX1) hγ_nonneg)
  have hmγα : p.m + p.γ - 1 ≤ p.α := by
    by_cases hβ0 : p.β = 0
    · rw [if_pos hβ0] at hrel; linarith only [hrel]
    · rw [if_neg hβ0] at hrel; linarith only [hrel, p.hγ]
  -- factorizations
  have hUfactor : U = uStar * X := by
    rw [hXDef]; field_simp [huStar.ne']
  have hLfactor : L = uStar * Y := by
    rw [hYDef]; field_simp [huStar.ne']
  have hUγ : U ^ p.γ = uStar ^ p.γ * X ^ p.γ := by
    rw [hUfactor, Real.mul_rpow huStar.le hX.le]
  have hLγ : L ^ p.γ = uStar ^ p.γ * Y ^ p.γ := by
    rw [hLfactor, Real.mul_rpow huStar.le hY.le]
  have hUα : U ^ p.α = uStar ^ p.α * X ^ p.α := by
    rw [hUfactor, Real.mul_rpow huStar.le hX.le]
  have hLα : L ^ p.α = uStar ^ p.α * Y ^ p.α := by
    rw [hLfactor, Real.mul_rpow huStar.le hY.le]
  have hUm : U ^ (p.m - 1) = uStar ^ (p.m - 1) * X ^ (p.m - 1) := by
    rw [hUfactor, Real.mul_rpow huStar.le hX.le]
  have hLm : L ^ (p.m - 1) = uStar ^ (p.m - 1) * Y ^ (p.m - 1) := by
    rw [hLfactor, Real.mul_rpow huStar.le hY.le]
  have hgapγ : U ^ p.γ - L ^ p.γ = uStar ^ p.γ * Gγ := by
    rw [hUγ, hLγ, hGγDef]; ring
  have hgapα : U ^ p.α - L ^ p.α = uStar ^ p.α * Gα := by
    rw [hUα, hLα, hGαDef]; ring
  have hvM0 : vStar * M0 ^ 2 = p.ν * uStar ^ p.γ * C ^ 2 := by
    calc vStar * M0 ^ 2 = (p.μ * vStar) * C ^ 2 := by rw [hM0sq]; ring
      _ = (p.ν * uStar ^ p.γ) * C ^ 2 := by rw [hvrel]
      _ = p.ν * uStar ^ p.γ * C ^ 2 := by ring
  -- rpow exponent arithmetic on uStar
  have hupγm : uStar ^ (p.m + p.γ - 1) = uStar ^ p.γ * uStar ^ (p.m - 1) := by
    rw [← Real.rpow_add huStar]; congr 1; ring
  have hup2γm : uStar ^ (p.m + p.γ - 1) * uStar ^ p.γ =
      uStar ^ (p.m + 2 * p.γ - 1) := by
    rw [← Real.rpow_add huStar]; congr 1; ring
  set A : ℝ := p.ν * uStar ^ (p.m + p.γ - 1) with hADef
  set D : ℝ := 2 + p.β * vStar * M0 ^ 2 with hDDef
  have hA : 0 ≤ A := (mul_pos p.hν (Real.rpow_pos_of_pos huStar _)).le
  -- absorption: Term1
  have habsX : X ^ (p.m - 1) * Gγ ≤ X ^ (p.m + p.γ - 1) - Y ^ (p.m + p.γ - 1) := by
    have := rpow_mul_gap_le_gap_add hY hY1 hX1 hm1 hγ_nonneg
    rw [hGγDef]
    have hexp : p.γ + (p.m - 1) = p.m + p.γ - 1 := by ring
    rw [hexp] at this
    exact this
  have hXYm : Y ^ (p.m - 1) ≤ X ^ (p.m - 1) :=
    Real.rpow_le_rpow hY.le (hY1.trans hX1) hm1
  have habsY : Y ^ (p.m - 1) * Gγ ≤ X ^ (p.m + p.γ - 1) - Y ^ (p.m + p.γ - 1) :=
    (mul_le_mul_of_nonneg_right hXYm hGγ).trans habsX
  have hmono1 : X ^ (p.m + p.γ - 1) - Y ^ (p.m + p.γ - 1) ≤ Gα := by
    rw [hGαDef]
    exact rpow_gap_mono_exponent_of_straddles_one hY hY1 hX1 hmγα
  have hTerm1 : Gγ * (X ^ (p.m - 1) + Y ^ (p.m - 1)) ≤ 2 * Gα := by
    have h1 : X ^ (p.m - 1) * Gγ ≤ Gα := habsX.trans hmono1
    have h2 : Y ^ (p.m - 1) * Gγ ≤ Gα := habsY.trans hmono1
    linarith only [h1, h2]
  -- linear term bound
  have hlinear :
      p.χ₀ * q * p.ν * (U ^ p.γ - L ^ p.γ) *
          (U ^ (p.m - 1) + L ^ (p.m - 1)) ≤
        (2 * (p.χ₀ * q) * A) * Gα := by
    rw [hgapγ, hUm, hLm]
    have hfe :
        p.χ₀ * q * p.ν * (uStar ^ p.γ * Gγ) *
            (uStar ^ (p.m - 1) * X ^ (p.m - 1) +
              uStar ^ (p.m - 1) * Y ^ (p.m - 1)) =
          (p.χ₀ * q * A) *
            (Gγ * (X ^ (p.m - 1) + Y ^ (p.m - 1))) := by
      rw [hADef, hupγm]; ring
    rw [hfe]
    have hcoef : 0 ≤ p.χ₀ * q * A := mul_nonneg hχweightpos.le hA
    calc (p.χ₀ * q * A) * (Gγ * (X ^ (p.m - 1) + Y ^ (p.m - 1)))
        ≤ (p.χ₀ * q * A) * (2 * Gα) :=
          mul_le_mul_of_nonneg_left hTerm1 hcoef
      _ = (2 * (p.χ₀ * q) * A) * Gα := by ring
  -- square term bound (Term2 vanishes when β = 0)
  have hupnn : 0 ≤ uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg huStar.le _)
      (Real.rpow_nonneg huStar.le _)) (Real.rpow_nonneg huStar.le _)
  have hcoef : 0 ≤ p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
      (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ) := by
    have hrest : 0 ≤ p.β * p.ν ^ 2 * C ^ 2 *
        (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ) :=
      mul_nonneg (mul_nonneg (mul_nonneg p.hβ (sq_nonneg _)) (sq_nonneg _)) hupnn
    have h := mul_nonneg hχweightpos.le hrest
    rwa [show p.χ₀ * q *
        (p.β * p.ν ^ 2 * C ^ 2 *
          (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ)) =
        p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
          (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ) from by ring] at h
  have hupeq : uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ =
      uStar ^ (p.m + 2 * p.γ - 1) := by
    rw [← Real.rpow_add huStar, ← Real.rpow_add huStar]; congr 1; ring
  have hTerm2coef : X ^ (p.m - 1) * Gγ ^ 2 ≤ Gα ∨ p.β = 0 := by
    by_cases hβ0 : p.β = 0
    · exact Or.inr hβ0
    · refine Or.inl ?_
      have h2γm : 2 * p.γ + (p.m - 1) ≤ p.α := by
        rw [if_neg hβ0] at hrel
        linarith only [hrel]
      rw [hGγDef, hGαDef]
      exact rpow_mul_sq_gap_le_gap hY hY1 hX1 hm1 hγ_nonneg h2γm
  have hsquare :
      p.χ₀ * q * p.β * U ^ (p.m - 1) *
          (C * (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 ≤
        (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
          uStar ^ (p.m + 2 * p.γ - 1)) * Gα := by
    rw [hgapγ, hUm]
    have hfe :
        p.χ₀ * q * p.β * (uStar ^ (p.m - 1) * X ^ (p.m - 1)) *
            (C * (p.ν * (uStar ^ p.γ * Gγ))) ^ 2 =
          (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
            (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ)) *
              (X ^ (p.m - 1) * Gγ ^ 2) := by ring
    rw [hfe]
    rcases hTerm2coef with hT2 | hβ0
    · calc
        (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
            (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ)) *
              (X ^ (p.m - 1) * Gγ ^ 2)
            ≤ (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
                (uStar ^ (p.m - 1) * uStar ^ p.γ * uStar ^ p.γ)) * Gα :=
              mul_le_mul_of_nonneg_left hT2 hcoef
        _ = (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
              uStar ^ (p.m + 2 * p.γ - 1)) * Gα := by rw [hupeq]
    · rw [hβ0]; simp
  -- combine
  have hbetaVM0 : p.β * vStar * M0 ^ 2 = p.β * p.ν * uStar ^ p.γ * C ^ 2 := by
    calc p.β * vStar * M0 ^ 2 = p.β * (vStar * M0 ^ 2) := by ring
      _ = p.β * (p.ν * uStar ^ p.γ * C ^ 2) := by rw [hvM0]
      _ = p.β * p.ν * uStar ^ p.γ * C ^ 2 := by ring
  have hcoeffExpand :
      (p.χ₀ * q) * A * D =
        2 * (p.χ₀ * q) * A +
          p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
            uStar ^ (p.m + 2 * p.γ - 1) := by
    rw [hDDef, hbetaVM0, hADef]
    have : p.ν * uStar ^ (p.m + p.γ - 1) * (p.β * p.ν * uStar ^ p.γ * C ^ 2) =
        p.β * p.ν ^ 2 * C ^ 2 * (uStar ^ (p.m + p.γ - 1) * uStar ^ p.γ) := by ring
    rw [show p.χ₀ * q * (p.ν * uStar ^ (p.m + p.γ - 1)) *
        (2 + p.β * p.ν * uStar ^ p.γ * C ^ 2) =
        2 * (p.χ₀ * q) * (p.ν * uStar ^ (p.m + p.γ - 1)) +
        p.χ₀ * q * (p.ν * uStar ^ (p.m + p.γ - 1) *
          (p.β * p.ν * uStar ^ p.γ * C ^ 2)) by ring, this, hup2γm]
    ring
  have hlogistic : p.b * (U ^ p.α - L ^ p.α) = p.a * Gα := by
    rw [hgapα, ← mul_assoc, hbuα]
  have hstep :
      p.χ₀ * q * p.ν * (U ^ p.γ - L ^ p.γ) *
            (U ^ (p.m - 1) + L ^ (p.m - 1)) +
          p.χ₀ * q * p.β * U ^ (p.m - 1) *
            (C * (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2 -
          p.b * (U ^ p.α - L ^ p.α) ≤
        (2 * (p.χ₀ * q) * A) * Gα +
          (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
            uStar ^ (p.m + 2 * p.γ - 1)) * Gα -
          p.a * Gα := by
    rw [hlogistic]
    exact sub_le_sub_right (add_le_add hlinear hsquare) _
  refine hstep.trans_eq ?_
  calc
    (2 * (p.χ₀ * q) * A) * Gα +
          (p.χ₀ * q * p.β * p.ν ^ 2 * C ^ 2 *
            uStar ^ (p.m + 2 * p.γ - 1)) * Gα - p.a * Gα =
        -(p.a - (p.χ₀ * q) * A * D) * Gα := by
      rw [hcoeffExpand]
      ring
    _ = _ := by
      rw [hADef, hDDef, hGαDef, hXDef, hYDef]
      ring
