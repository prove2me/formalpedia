-- Prove2me | solution 1 for BOLDSelect.Balance.bold_learns_gamma_pics_optimal_allocation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:42:45.952014+00:00
-- url     : https://prove2.me/submissions/08e6672e-3168-45bf-9859-bd0f9f66c3ac

import Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
import Theorems.hex_f2.hex_bc.Thm_BOLDSelect_Balance_bold_learns_gamma_optimal_allocation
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

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E q) ∧
      (∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x))) →
        Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
            (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (q x)) := by
  intro E
  obtain ⟨q, hq, hq1, hopt, hae⟩ := bold_learns_gamma_optimal_allocation hM P Fam k hk hFam μ hμ
    hμpos xstar hxstar W hW θ0 hθ0 X hX
  have hne : ∃ x, x ≠ xstar := by
    by_cases h : xstar = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [h]; intro h'; simp [Fin.ext_iff] at h'
    · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
  refine ⟨q, hq, hq1, fun β hβ hβ1 => ?_, fun N hN => ?_, hae⟩
  · obtain ⟨x0, hx0⟩ := hne
    have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
    refine le_ciInf fun x => ?_
    obtain ⟨y, hy, hle⟩ := hopt β (fun z => (hβ z).le) hβ1 x.1 x.2
    refine (ciInf_le (Finite.bddBelow_range _) ⟨y, hy⟩).trans ?_
    rw [fp_inf Fam k hk hFam μ hμpos xstar y (hxstar y hy) β hβ,
      fp_inf Fam k hk hFam μ hμpos xstar x.1 (hxstar x.1 x.2) q hq] at hle
    have hU0 : 0 < (q xstar * k xstar + q x.1 * k x.1) /
        (q xstar * k xstar / μ xstar + q x.1 * k x.1 / μ x.1) := by
      have := mul_pos (hq xstar) (hk xstar); have := mul_pos (hq x.1) (hk x.1)
      have := hμpos xstar; have := hμpos x.1; positivity
    have h1 := fp_phi_nonneg _ (div_pos hU0 (hμpos xstar))
    have h2 := fp_phi_nonneg _ (div_pos hU0 (hμpos x.1))
    have := hq xstar; have := hq x.1; have := hk xstar; have := hk x.1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  · have hF : ∀ x, (fun x => Fam x (μ x)) x = gammaMeasure (k x) (k x / μ x) := fun x => by
      simp only [hFam, if_pos (hμpos x)]
    have hpos : ∀ x, 0 < q xstar * k xstar / μ xstar + q x * k x / μ x := fun x => by
      have := hq xstar; have := hq x; have := hk xstar; have := hk x
      have := hμpos xstar; have := hμpos x; positivity
    exact gamma_pics_rate P (fun x => Fam x (μ x)) W hW k μ hk hμpos hF xstar hne
      (fun x hx => (hxstar x hx).le) N q hq hN
      (fun x => (q xstar * k xstar + q x * k x) /
        (q xstar * k xstar / μ xstar + q x * k x / μ x))
      (fun x => by
        have := hq xstar; have := hq x; have := hk xstar; have := hk x
        have := hpos x; positivity)
      (fun x _ => by
        have h0 : 0 < q xstar * k xstar + q x * k x := by
          have := mul_pos (hq xstar) (hk xstar); have := mul_pos (hq x) (hk x); linarith
        rw [div_div_eq_mul_div]; field_simp)


