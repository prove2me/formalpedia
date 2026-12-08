-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_pics_optimal_allocation_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:36:00.897841+00:00
-- url     : https://prove2.me/submissions/fe94f2d8-435d-4b93-8b5f-14847173f872

import Theorems.hex_04.hex_d3.Thm_BOLDSelect_Balance_gamma_optimal_allocation_unique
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

theorem solution {M : ℕ} (k μ : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hμ : ∀ x, 0 < μ x) (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by
  intro E α β hα hα1 hβ hβ1 hoptα hoptβ
  let Fam : Fin M → ℝ → Measure ℝ := fun x θ =>
    if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ
  have hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ :=
    fun _ _ => rfl
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  have conv : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E γ) →
      ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ x) * rateE Fam x v (μ x)) := by
    intro γ hγ hopt δ hδ hδ1 x hx
    obtain ⟨y, hy⟩ := exists_eq_ciInf_of_finite (f := fun x : {x : Fin M // x ≠ xstar} =>
      δ xstar * (k xstar * ((δ xstar * k xstar + δ x * k x) /
            (δ xstar * k xstar / μ xstar + δ x * k x / μ x) / μ xstar - 1 -
            Real.log ((δ xstar * k xstar + δ x * k x) /
              (δ xstar * k xstar / μ xstar + δ x * k x / μ x) / μ xstar))) +
        δ x * (k x * ((δ xstar * k xstar + δ x * k x) /
            (δ xstar * k xstar / μ xstar + δ x * k x / μ x) / μ x - 1 -
            Real.log ((δ xstar * k xstar + δ x * k x) /
              (δ xstar * k xstar / μ xstar + δ x * k x / μ x) / μ x))))
    refine ⟨y.1, y.2, ?_⟩
    rw [fp_inf Fam k hk hFam μ hμ xstar y.1 (hxstar y.1 y.2) δ hδ,
      fp_inf Fam k hk hFam μ hμ xstar x (hxstar x hx) γ hγ]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq hy) (le_trans (hopt δ hδ hδ1) ?_)
    exact ciInf_le (f := fun x : {x : Fin M // x ≠ xstar} =>
      γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
      (Finite.bddBelow_range _) ⟨x, hx⟩
  exact gamma_optimal_allocation_unique Fam k hk hFam μ hμ xstar hxstar α β hα hα1 hβ hβ1
    ⟨x0, hx0⟩ (conv α hα hoptα) (conv β hβ hoptβ)


