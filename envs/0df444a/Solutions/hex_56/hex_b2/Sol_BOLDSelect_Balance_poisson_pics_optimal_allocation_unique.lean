-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_pics_optimal_allocation_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:40:15.0661+00:00
-- url     : https://prove2.me/submissions/1b53cbb2-eacd-4df6-b5de-3ff807683e44

import Theorems.hex_30.hex_52.Thm_BOLDSelect_Balance_poisson_optimal_allocation_unique
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma pq_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_min (A B l1 l2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hv : 0 < v) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    A * (U * Real.log (U / l1) - U + l1) + B * (U * Real.log (U / l2) - U + l2) ≤
      A * (v * Real.log (v / l1) - v + l1) + B * (v * Real.log (v / l2) - v + l2) := by
  set L := (A * Real.log l1 + B * Real.log l2) / (A + B) with hL
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log l1 + B * Real.log l2 := by
    rw [hL]; field_simp
  have hψ := pq_psi_nonneg v U hv hU0
  rw [Real.log_div hv.ne' hU0.ne', hlogU] at hψ
  rw [Real.log_div hU0.ne' h1.ne', Real.log_div hU0.ne' h2.ne', Real.log_div hv.ne' h1.ne',
    Real.log_div hv.ne' h2.ne', hlogU]
  have e : (A * (v * (Real.log v - Real.log l1) - v + l1) +
      B * (v * (Real.log v - Real.log l2) - v + l2)) -
      (A * (U * (L - Real.log l1) - U + l1) + B * (U * (L - Real.log l2) - U + l2)) =
      (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination (v - U) * key
  nlinarith [mul_nonneg (add_pos hA hB).le hψ]

lemma pq_between (A B l1 l2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hlt : l2 < l1) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    l2 < U ∧ U < l1 := by
  have hlog := Real.log_lt_log h2 hlt
  rw [hU]
  constructor
  · have : Real.log l2 < (A * Real.log l1 + B * Real.log l2) / (A + B) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_log h2).symm.trans_lt (Real.exp_lt_exp.2 this)
  · have : (A * Real.log l1 + B * Real.log l2) / (A + B) < Real.log l1 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_lt_exp.2 this).trans_eq (Real.exp_log h1)

lemma pq_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _

lemma pq_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (γ : Fin M → ℝ)
    (hγ : ∀ x, 0 < γ x) (v : ℝ) (hv : 0 < v) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (lam w) =
      ENNReal.ofReal (γ xstar * (v * Real.log (v / lam xstar) - v + lam xstar) +
        γ w * (v * Real.log (v / lam w) - v + lam w)) := by
  have h1 := pq_psi_nonneg v _ hv (hlam xstar)
  have h2 := pq_psi_nonneg v _ hv (hlam w)
  have := hγ xstar; have := hγ w
  rw [pq_rate Fam hFam xstar v _ (hlam _) hv, pq_rate Fam hFam w v _ (hlam _) hv,
    ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma pq_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x) (xstar w : Fin M) (hw : lam w < lam xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (U : ℝ)
    (hU : U = Real.exp ((γ xstar * Real.log (lam xstar) + γ w * Real.log (lam w)) /
      (γ xstar + γ w))) :
    (⨅ v ∈ Icc (lam w) (lam xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (lam w)) =
      ENNReal.ofReal (γ xstar * (U * Real.log (U / lam xstar) - U + lam xstar) +
        γ w * (U * Real.log (U / lam w) - U + lam w)) := by
  obtain ⟨b1, b2⟩ := pq_between _ _ _ _ U (hγ xstar) (hγ w) (hlam xstar) (hlam w) hw hU
  have hU0 : 0 < U := (hlam w).trans b1
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [pq_val Fam hFam lam hlam xstar w γ hγ U hU0]
  · refine le_iInf₂ fun v hv => ?_
    have hv0 : 0 < v := lt_of_lt_of_le (hlam w) hv.1
    rw [pq_val Fam hFam lam hlam xstar w γ hγ v hv0]
    exact ENNReal.ofReal_le_ofReal
      (pq_min _ _ _ _ v U (hγ xstar) (hγ w) (hlam xstar) (hlam w) hv0 hU)

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → lam x < lam xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = Real.exp ((γ xstar * Real.log (lam xstar) + γ x * Real.log (lam x)) /
      (γ xstar + γ x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / lam xstar) - U γ x + lam xstar) +
        γ x * (U γ x * Real.log (U γ x / lam x) - U γ x + lam x))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by
  intro E α β hα hα1 hβ hβ1 hoptα hoptβ
  let Fam : Fin M → ℝ → Measure ℝ := fun _ θ =>
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ
  have hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ :=
    fun _ _ => rfl
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  have conv : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E γ) →
      ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (lam y) (lam xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (lam xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (lam y)) ≤
        (⨅ v ∈ Icc (lam x) (lam xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (lam xstar) +
          ENNReal.ofReal (γ x) * rateE Fam x v (lam x)) := by
    intro γ hγ hopt δ hδ hδ1 x hx
    obtain ⟨y, hy⟩ := exists_eq_ciInf_of_finite (f := fun x : {x : Fin M // x ≠ xstar} =>
      δ xstar * (U δ x * Real.log (U δ x / lam xstar) - U δ x + lam xstar) +
        δ x * (U δ x * Real.log (U δ x / lam x) - U δ x + lam x))
    refine ⟨y.1, y.2, ?_⟩
    rw [pq_inf Fam hFam lam hlam xstar y.1 (hxstar y.1 y.2) δ hδ (U δ y.1) (hU δ y.1),
      pq_inf Fam hFam lam hlam xstar x (hxstar x hx) γ hγ (U γ x) (hU γ x)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (le_of_eq hy) (le_trans (hopt δ hδ hδ1) ?_)
    exact ciInf_le (f := fun x : {x : Fin M // x ≠ xstar} =>
      γ xstar * (U γ x * Real.log (U γ x / lam xstar) - U γ x + lam xstar) +
        γ x * (U γ x * Real.log (U γ x / lam x) - U γ x + lam x))
      (Finite.bddBelow_range _) ⟨x, hx⟩
  exact poisson_optimal_allocation_unique Fam hFam lam hlam xstar hxstar α β hα hα1 hβ hβ1
    ⟨x0, hx0⟩ (conv α hα hoptα) (conv β hβ hoptβ)


