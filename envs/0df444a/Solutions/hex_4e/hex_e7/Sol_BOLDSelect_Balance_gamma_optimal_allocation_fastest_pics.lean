-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_optimal_allocation_fastest_pics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:15:44.375055+00:00
-- url     : https://prove2.me/submissions/a656af35-523a-42af-856b-8589ed98c452

import Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
import Theorems.hex_9e.hex_4d.Thm_BOLDSelect_Balance_gamma_closed_form_balance_optimal
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma fp_min (A B p q v : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) :
    A * (((A + B) / (A / p + B / q)) / p - 1 - Real.log (((A + B) / (A / p + B / q)) / p)) +
      B * (((A + B) / (A / p + B / q)) / q - 1 - Real.log (((A + B) / (A / p + B / q)) / q)) ≤
    A * (v / p - 1 - Real.log (v / p)) + B * (v / q - 1 - Real.log (v / q)) := by
  set L := A / p + B / q with hL
  have hL0 : 0 < L := by positivity
  set v0 := (A + B) / L with hv0
  have hv00 : 0 < v0 := by positivity
  have hvL : v0 * L = A + B := by rw [hv0]; field_simp
  have h1 : Real.log (v0 / p) = Real.log v0 - Real.log p := Real.log_div hv00.ne' hp.ne'
  have h2 : Real.log (v0 / q) = Real.log v0 - Real.log q := Real.log_div hv00.ne' hq.ne'
  have h3 : Real.log (v / p) = Real.log v - Real.log p := Real.log_div hv.ne' hp.ne'
  have h4 : Real.log (v / q) = Real.log v - Real.log q := Real.log_div hv.ne' hq.ne'
  have h5 : Real.log (v / v0) = Real.log v - Real.log v0 := Real.log_div hv.ne' hv00.ne'
  have h6 := Real.log_le_sub_one_of_pos (div_pos hv hv00)
  rw [h1, h2, h3, h4]
  have e : A * (v / p) + B * (v / q) - (A * (v0 / p) + B * (v0 / q)) = (A + B) * (v / v0 - 1) := by
    have : A * (v / p) + B * (v / q) = v * L := by rw [hL]; ring
    have h' : A * (v0 / p) + B * (v0 / q) = v0 * L := by rw [hL]; ring
    rw [this, h', ← hvL]; field_simp
  rw [h5] at h6
  have hAB : 0 < A + B := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 hAB.le]

lemma fp_between (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    q < (A + B) / (A / p + B / q) ∧ (A + B) / (A / p + B / q) < p := by
  have hL0 : 0 < A / p + B / q := by positivity
  constructor
  · rw [lt_div_iff₀ hL0]
    have : q * (A / p) < A := by
      rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith
    have h2 : q * (B / q) = B := by field_simp
    nlinarith
  · rw [div_lt_iff₀ hL0, mul_add]
    have h1 : p * (A / p) = A := by field_simp
    have h2 : B < p * (B / q) := by rw [mul_div_assoc', lt_div_iff₀ hq]; nlinarith
    linarith

lemma fp_phi_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ s - 1 - Real.log s := by
  have := Real.log_le_sub_one_of_pos hs; linarith

lemma fp_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar w : Fin M) (hw : μ w < μ xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) =
      ENNReal.ofReal
        (γ xstar * (k xstar * ((γ xstar * k xstar + γ w * k w) /
            (γ xstar * k xstar / μ xstar + γ w * k w / μ w) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ w * k w) /
              (γ xstar * k xstar / μ xstar + γ w * k w / μ w) / μ xstar))) +
          γ w * (k w * ((γ xstar * k xstar + γ w * k w) /
            (γ xstar * k xstar / μ xstar + γ w * k w / μ w) / μ w - 1 -
            Real.log ((γ xstar * k xstar + γ w * k w) /
              (γ xstar * k xstar / μ xstar + γ w * k w / μ w) / μ w)))) := by
  have hrate : ∀ x v θ, 0 < θ → 0 < v →
      rateE Fam x v θ = ENNReal.ofReal (k x * (v / θ - 1 - Real.log (v / θ))) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_gamma Fam k hk hFam x v θ hθ, if_pos hv]
    exact EReal.real_coe_toENNReal _
  set A := γ xstar * k xstar with hA
  set B := γ w * k w with hB
  have hA0 : 0 < A := mul_pos (hγ _) (hk _)
  have hB0 : 0 < B := mul_pos (hγ _) (hk _)
  set U := (A + B) / (A / μ xstar + B / μ w) with hU
  set F : ℝ → ℝ := fun v =>
    A * (v / μ xstar - 1 - Real.log (v / μ xstar)) + B * (v / μ w - 1 - Real.log (v / μ w))
    with hF
  have hval : ∀ v ∈ Icc (μ w) (μ xstar),
      ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F v) := by
    intro v hv
    have hv0 : 0 < v := lt_of_lt_of_le (hμpos w) hv.1
    have h1 := fp_phi_nonneg _ (div_pos hv0 (hμpos xstar))
    have h2 := fp_phi_nonneg _ (div_pos hv0 (hμpos w))
    have := hk xstar; have := hk w; have := hγ xstar; have := hγ w
    rw [hrate xstar v _ (hμpos _) hv0, hrate w v _ (hμpos _) hv0,
      ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; simp only [hF, hA, hB]; ring
  obtain ⟨b1, b2⟩ := fp_between A B (μ xstar) (μ w) hA0 hB0 (hμpos _) (hμpos _) hw
  have hFU : F U = γ xstar * (k xstar * (U / μ xstar - 1 - Real.log (U / μ xstar))) +
      γ w * (k w * (U / μ w - 1 - Real.log (U / μ w))) := by
    simp only [hF, hA, hB]; ring
  rw [← hFU]
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [hval _ ⟨b1.le, b2.le⟩]
  · refine le_iInf₂ fun v hv => ?_
    rw [hval v hv]
    exact ENNReal.ofReal_le_ofReal
      (fp_min A B (μ xstar) (μ w) v hA0 hB0 (hμpos _) (hμpos _) (lt_of_lt_of_le (hμpos w) hv.1))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (k μ : Fin M → ℝ) (hk : ∀ x, 0 < k x) (hμ : ∀ x, 0 < μ x)
    (hF : ∀ x, F x = gammaMeasure (k x) (k x / μ x))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (U : Fin M → ℝ) (hU : ∀ x, U x = (q xstar * k xstar + q x * k x) /
      (q xstar * k xstar / μ xstar + q x * k x / μ x))
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      k xstar * (U x / μ xstar - 1 - Real.log (U x / μ xstar)) /
        (k x * (U x / μ x - 1 - Real.log (U x / μ x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * k xstar * Real.log (μ xstar / U y) + q y * k y * Real.log (μ y / U y) =
      q xstar * k xstar * Real.log (μ xstar / U z) + q z * k z * Real.log (μ z / U z))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q)) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N' xstar n), W xstar j ω) / N' xstar n ≤
          (∑ j ∈ Finset.range (N' x n), W x j ω) / N' x n}) / n) atTop (𝓝 (E β)) ∧
    E β ≤ E q := by
  intro E
  have hrate : ∀ (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (L : Fin M → ℕ → ℕ)
      (hL : ∀ x, Tendsto (fun n : ℕ => (L x n : ℝ) / n) atTop (𝓝 (γ x))),
      Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (L xstar n), W xstar j ω) / L xstar n ≤
          (∑ j ∈ Finset.range (L x n), W x j ω) / L x n}) / n) atTop (𝓝 (E γ)) := by
    intro γ hγ L hL
    have hpos : ∀ x, 0 < γ xstar * k xstar / μ xstar + γ x * k x / μ x := fun x => by
      have := hγ xstar; have := hγ x; have := hk xstar; have := hk x
      have := hμ xstar; have := hμ x; positivity
    exact gamma_pics_rate P F W hW k μ hk hμ hF xstar hne
      (fun x hx => (hxstar x hx).le) L γ hγ hL
      (fun x => (γ xstar * k xstar + γ x * k x) /
        (γ xstar * k xstar / μ xstar + γ x * k x / μ x))
      (fun x => by
        have := hγ xstar; have := hγ x; have := hk xstar; have := hk x
        have := hpos x; positivity)
      (fun x _ => by
        have h0 : 0 < γ xstar * k xstar + γ x * k x := by
          have := mul_pos (hγ xstar) (hk xstar); have := mul_pos (hγ x) (hk x); linarith
        rw [div_div_eq_mul_div]; field_simp)
  refine ⟨hrate q hq N hN, hrate β hβ N' hN', ?_⟩
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  let Fam : Fin M → ℝ → Measure ℝ := fun x θ =>
    if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ
  have hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ :=
    fun _ _ => rfl
  refine le_ciInf fun x => ?_
  obtain ⟨y, hy, hle⟩ := gamma_closed_form_balance_optimal Fam k hk hFam μ hμ xstar hxstar
    q hq hq1 U hU h5 h6 β (fun z => (hβ z).le) hβ1 x.1 x.2
  refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
  rw [fp_inf Fam k hk hFam μ hμ xstar y (hxstar y hy) β hβ,
    fp_inf Fam k hk hFam μ hμ xstar x.1 (hxstar x.1 x.2) q hq] at hle
  have hnn : 0 ≤ q xstar * (k xstar * ((q xstar * k xstar + q x.1 * k x.1) /
            (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) / μ xstar - 1 -
            Real.log ((q xstar * k xstar + q x.1 * k x.1) /
              (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) / μ xstar))) +
        q x.1 * (k x.1 * ((q xstar * k xstar + q x.1 * k x.1) /
            (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) / μ x.1 - 1 -
            Real.log ((q xstar * k xstar + q x.1 * k x.1) /
              (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) / μ x.1))) := by
    have hD : 0 < q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1 := by
      have := hq xstar; have := hq x.1; have := hk xstar; have := hk x.1
      have := hμ xstar; have := hμ x.1; positivity
    have hU0 : 0 < (q xstar * k xstar + q x.1 * k x.1) /
        (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) := by
      have := mul_pos (hq xstar) (hk xstar); have := mul_pos (hq x.1) (hk x.1); positivity
    have h1 := fp_phi_nonneg _ (div_pos hU0 (hμ xstar))
    have h2 := fp_phi_nonneg _ (div_pos hU0 (hμ x.1))
    have := hq xstar; have := hq x.1; have := hk xstar; have := hk x.1
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hle


