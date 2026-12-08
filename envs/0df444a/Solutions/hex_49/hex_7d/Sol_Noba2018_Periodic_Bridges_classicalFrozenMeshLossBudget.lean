-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenMeshLossBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:48.983077+00:00
-- url     : https://prove2.me/submissions/1e5bfe13-6ac0-4264-8252-1d02457cfd5a

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_be.hex_f9.Thm_Noba2018_Periodic_Bridges_classicalFundedNonterminalCell
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

/-- For the actual funded classical strategy, every ordinary deterministic
cell can pay for its dividends by the test loss. The sole excess is the
positive part in the last, right-ceiling cell. The time-zero atom is
included and paid for by a separate funded secant. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q : ℝ) (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hδ : 0 ≤ δ) (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ t ≤ θ, x + δ + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hactive : ∀ i < k, u i < θ) :
    let A := classicalFrozenPaid X D x ω θ
    let E := fun t : ℝ≥0 => Real.exp (-(q * (t : ℝ)))
    let V := fun i => x + δ + X.X (u i) ω - A (u i)
    let B := fun i => x + δ + X.X (u (i+1)) ω - A (u i)
    let src := fun i => E (u (i+1)) * w (B i) - E (u i) * w (V i)
    let cost := fun i => E (u (i+1)) * (A (u (i+1)) - A (u i))
    let adj := fun i => cost i + E (u (i+1)) * (w (V (i+1)) - w (B i))
    E (u k) * w (V k) + (A 0 + ∑ i ∈ Finset.range k, cost i) ≤
      w (x + δ) + (∑ i ∈ Finset.range k, src i) +
        (if k = 0 then 0 else max 0 (adj (k-1))) := by
  let A := classicalFrozenPaid X D x ω θ
  let E := fun t : ℝ≥0 => Real.exp (-(q * (t : ℝ)))
  let V := fun i => x + δ + X.X (u i) ω - A (u i)
  let B := fun i => x + δ + X.X (u (i+1)) ω - A (u i)
  let F := fun i => E (u i) * w (V i)
  let src := fun i => E (u (i+1)) * w (B i) - F i
  let cost := fun i => E (u (i+1)) * (A (u (i+1)) - A (u i))
  let adj := fun i => cost i + E (u (i+1)) * (w (V (i+1)) - w (B i))
  change F k + (A 0 + ∑ i ∈ Finset.range k, cost i) ≤
    w (x+δ) + (∑ i ∈ Finset.range k, src i) + (if k=0 then 0 else max 0 (adj (k-1)))
  have hA0 : A 0 = rightLimit D 0 ω := by
    by_cases h : θ = 0
    · simp [A,classicalFrozenPaid,h]
    · have hp : (0 : ℝ≥0) < θ := pos_of_ne_zero h
      simp [A,classicalFrozenPaid,hp]
  have hInit : F 0 + A 0 ≤ w (x+δ) := by
    have ha : 0 ≤ A 0 := by rw [hA0,← hD.1.1 ω]; exact at_le_rightLimit D hD.1 ω 0
    have hfund := hD.2 ω 0 (Or.inl rfl)
    change rightLimit D 0 ω - D 0 ω ≤ x + X.X 0 ω - D 0 ω at hfund
    rw [X.X_zero,← hA0] at hfund
    have hp : 0 ≤ x+δ-A 0 := by linarith
    have hle : x+δ-A 0 ≤ x+δ := by linarith
    have hRX := hR 0 (by positivity)
    rw [X.X_zero,add_zero] at hRX
    have hs := (convex_Icc 0 R).mul_sub_le_image_sub_of_le_deriv
      hw.continuous.continuousOn hw.differentiableOn
      (fun z hz => hw' z (interior_subset hz))
      _ ⟨hp,hle.trans hRX⟩ _ ⟨hp.trans hle,hRX⟩ hle
    rw [one_mul] at hs
    have hF0 : F 0 = w (x+δ-A 0) := by simp [F,E,V,hu0,X.X_zero]
    rw [hF0]
    linarith
  have hNonterminal (i : ℕ) (hi : i+1 < k) : adj i ≤ 0 := by
    have ht := hactive (i+1) hi
    have hs : u i < θ := (hu (Nat.le_succ i)).trans_lt ht
    have H := classicalFundedNonterminalCell X D x hD ω (u i) (u (i+1))
      (hu (Nat.le_succ i)) (Or.inr ((ENNReal.coe_lt_coe.mpr ht).trans_le hθ))
      δ R q hδ (hR _ ht.le) w hw hw'
    change _ ∧ _ ∧ _ ∧ _ ∧ _ at H
    have hL := H.2.2.2.2
    dsimp [adj,cost,E,V,B,A,classicalFrozenPaid]
    rw [if_pos hs,if_pos ht]
    linarith
  have hAdjSum : (∑ i ∈ Finset.range k, adj i) ≤
      (if k=0 then 0 else max 0 (adj (k-1))) := by
    cases k with
    | zero => simp
    | succ n =>
      have hn : (∑ i ∈ Finset.range n, adj i) ≤ 0 := Finset.sum_nonpos
        (fun i hi => hNonterminal i (Nat.succ_lt_succ (Finset.mem_range.mp hi)))
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      linarith [le_max_right 0 (adj n)]
  have he (i : ℕ) : F (i+1) - F i = src i + adj i - cost i := by
    dsimp [F,src,adj,cost]
    ring
  have htel : F k - F 0 =
      (∑ i ∈ Finset.range k, src i) + (∑ i ∈ Finset.range k, adj i) -
        (∑ i ∈ Finset.range k, cost i) := by
    rw [← Finset.sum_range_sub F,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact he i
  linarith
