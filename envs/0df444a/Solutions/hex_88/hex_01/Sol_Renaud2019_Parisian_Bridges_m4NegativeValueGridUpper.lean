-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4NegativeValueGridUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:11:26.256488+00:00
-- url     : https://prove2.me/submissions/96364ca2-883a-4163-8813-499563bb2769

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_04.hex_27.Thm_Renaud2019_Parisian_Bridges_m4CappedRecoveryGridPolicyDensity
import Theorems.hex_de.hex_a4.Thm_Renaud2019_Parisian_Bridges_m4NegativeRecoveryStopping
import Theorems.hex_0f.hex_41.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridValueBound
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An arbitrary negative-start policy is dominated by the common
weighted recovery factor times zero-start value. Each approximation
uses the actual history-dependent grid, not a deterministically
restarted version of the original policy. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hx : x ≤ 0) (hp : 0 < p) (hq : 0 ≤ q)
    (V : ℕ → ℕ → ℝ → ℝ≥0∞) (hV : ∀ n i, Measurable (V n i) ∧ Monotone (V n i))
    (hBound : ∀ n, V n 0 0 ≤ optimalValue L p q 0) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
    (∀ n i, i < N n → ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h n:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) (h n) ω).toReal)) *
          V n (i+1) (z-a+L.X (h n) ω) ∂P) ≤ V n i z) →
    optimalValue L p q x ≤ killedUpValue L p q x 0 * optimalValue L p q 0 := by
  dsimp only
  intro hBell
  let T := firstUp L x 0
  let N (n : ℕ) := (n+1)*(2:ℕ)^n
  let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
  let s (n : ℕ) (ω : Ω) := (min (T ω) (n:ℝ≥0∞)).toNNReal
  let g (n k : ℕ) (ω : Ω) := s n ω+(k:ℝ≥0)/(2:ℝ≥0)^n
  let E (n : ℕ) : Set Ω := {ω | T ω ≤ (n:ℝ≥0∞)}
  have hG (n k : ℕ) (ω : Ω) : s n ω+(k:ℝ≥0)*h n = g n k ω := by
    simp [g,h,div_eq_mul_inv]
  have hPos (n : ℕ) : 0 < h n := by unfold h; positivity
  have hT := (Bridges.m4NegativeRecoveryStopping L hL x hx).2
  unfold optimalValue at *
  apply iSup_le
  intro D
  apply iSup_le
  intro hD
  rw [(occupation_discount L hL p q hp hq).2 x D hD]
  obtain ⟨hGs,Dg,hDg,hFatou⟩ := Bridges.m4CappedRecoveryGridPolicyDensity L hL x p q hx hp.le D hD
  refine hFatou.trans (liminf_le_of_frequently_le' (.of_forall fun n => ?_))
  obtain ⟨hPol,_,hEs,d,hd,hd0,hoff,hshape⟩ := hDg n
  let w (ω : Ω) := if ω ∈ E n then ENNReal.ofReal (Real.exp (-q*(s n ω:ℝ)
    -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s n ω) ω).toReal)) else 0
  have hs (i : ℕ) : IsStoppingTime 𝓕 (fun ω => ((s n ω+(i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0)) := by
    simpa only [hG] using hGs n i
  have hh (i : ℕ) : (hGs n i).measurableSpace ≤ (hs i).measurableSpace :=
    (hGs n i).measurableSpace_mono (hs i) (fun ω => by
      change (g n i ω : WithTop ℝ≥0) ≤ ((s n ω+(i:ℝ≥0)*h n:ℝ≥0):WithTop ℝ≥0)
      rw [hG])
  have he (ω : Ω) (hE : ω ∈ E n) : T ω ≤ (n:ℝ≥0∞) := hE
  have hsT (ω : Ω) (hE : ω ∈ E n) : s n ω = (T ω).toNNReal := by
    simp [s,min_eq_left (he ω hE)]
  have hx0 (ω : Ω) (hE : ω ∈ E n) : x+L.X (s n ω) ω = 0 := by
    rw [hsT ω hE]
    exact hT ω ((he ω hE).trans_lt (ENNReal.natCast_lt_top n))
  have hD' : Dg n = (fun t ω => ∑ j : Fin (N n), if s n ω+(j:ℝ≥0)*h n < t then d j ω else 0) := by
    funext t ω
    simpa only [hG] using hshape t ω
  have H := Bridges.m4FiniteGridValueBound L hL x p q hp.le (h n) (hPos n) (N n) (s n) (E n) hs
    (fun i => hh i _ (hEs i)) d (fun i => (hd i).mono (hh i) le_rfl) hd0 hoff hx0
    (V n) (hV n) (hBell n) (hD' ▸ hPol)
  have hW : (∫⁻ ω, w ω ∂P) ≤ killedUpValue L p q x 0 := by
    unfold killedUpValue
    apply lintegral_mono
    intro ω
    by_cases hE : ω ∈ E n
    · have hfin : T ω ≠ ⊤ := ((he ω hE).trans_lt (ENNReal.natCast_lt_top n)).ne
      simp only [w,if_pos hE,hsT ω hE,T,if_neg hfin,ENNReal.coe_toNNReal_eq_toReal,le_refl]
    · simp [w,hE]
  rw [hD']
  refine H.trans (mul_le_mul' ?_ (hBound n))
  refine (le_of_eq (lintegral_congr ?_)).trans hW
  intro ω
  by_cases hE : ω ∈ E n <;> simp [w,hE]
