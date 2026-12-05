-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.descending_factor_normalization_from_real_calendar_strips
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:49:06.105708+00:00
-- url     : https://prove2.me/submissions/452a1356-d26b-42b1-abe2-d05ce28ff273

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

set_option autoImplicit false
open Filter Set Topology

/-- A positive-rate Wiener--Hopf identity known in a real strip determines
the zero-calendar-rate factor. The two height parameters are compared
before the calendar rate vanishes, so no limiting killing rate is divided out. -/
theorem solution (ψ Φ : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hψ : AnalyticOnNhd ℝ ψ (Ioi 0))
    (hK : ∀ p : ℝ, 0 < p → AnalyticOnNhd ℝ (K p) (Ioi 0))
    (hΦ0 : 0 ≤ Φ 0) (hΦ : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 (Φ 0)))
    (hK0 : ∀ β : ℝ, 0 < β →
      Tendsto (fun p => K p β) (𝓝[>] (0 : ℝ)) (𝓝 (K 0 β)))
    (hStrip : ∀ p : ℝ, 0 < p →
      ∃ b : ℝ, 0 < b ∧ ∀ β ∈ Ioo 0 b,
        p * (β - Φ p) * K p β = Φ p * (ψ β - p) * K p 0)
    (hψpos : ∀ β : ℝ, Φ 0 < β → 0 < ψ β)
    (hKpos : ∀ β : ℝ, Φ 0 < β → 0 < K 0 β) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, Φ 0 < β →
      K 0 β = c * (ψ β / (β - Φ 0)) := by
  have hAll (p : ℝ) (hp : 0 < p) (β : ℝ) (hβ : 0 < β) :
      p * (β - Φ p) * K p β = Φ p * (ψ β - p) * K p 0 := by
    obtain ⟨b, hb, hE⟩ := hStrip p hp
    have hL : AnalyticOnNhd ℝ (fun z : ℝ => p * (z - Φ p) * K p z) (Ioi 0) :=
      (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul (hK p hp)
    have hR : AnalyticOnNhd ℝ (fun z : ℝ => Φ p * (ψ z - p) * K p 0) (Ioi 0) :=
      (analyticOnNhd_const.mul (hψ.sub analyticOnNhd_const)).mul analyticOnNhd_const
    have hm : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by positivity, by linarith⟩
    have he : (fun z : ℝ => p * (z - Φ p) * K p z) =ᶠ[𝓝 (b/2)]
        (fun z : ℝ => Φ p * (ψ z - p) * K p 0) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm) hE
    exact hL.eqOn_of_preconnected_of_eventuallyEq hR
      (convex_Ioi _).isPreconnected hm.1 he hβ
  have hCross (p : ℝ) (hp : 0 < p) (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
      (β - Φ p) * K p β * (ψ γ - p) = (γ - Φ p) * K p γ * (ψ β - p) := by
    have hB := hAll p hp β hβ
    have hG := hAll p hp γ hγ
    have HH : p * ((β - Φ p) * K p β * (ψ γ - p) -
        (γ - Φ p) * K p γ * (ψ β - p)) = 0 := by
      linear_combination (ψ γ - p) * hB - (ψ β - p) * hG
    exact sub_eq_zero.mp ((mul_eq_zero.mp HH).resolve_left hp.ne')
  have hCross0 (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
      (β - Φ 0) * K 0 β * ψ γ = (γ - Φ 0) * K 0 γ * ψ β := by
    have hp : Tendsto (fun p : ℝ => p) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hL (a b : ℝ) (ha : 0 < a) :
        Tendsto (fun p => (a - Φ p) * K p a * (ψ b - p)) (𝓝[>] (0 : ℝ))
          (𝓝 ((a - Φ 0) * K 0 a * ψ b)) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds.sub hΦ).mul (hK0 a ha)).mul (tendsto_const_nhds.sub hp)
    have he : (fun p => (β - Φ p) * K p β * (ψ γ - p)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun p => (γ - Φ p) * K p γ * (ψ β - p)) :=
      Filter.mem_of_superset self_mem_nhdsWithin fun p hp => hCross p hp β γ hβ hγ
    exact tendsto_nhds_unique ((hL β γ hβ).congr' he) (hL γ β hγ)
  let γ : ℝ := Φ 0 + 1
  have hγ : Φ 0 < γ := lt_add_of_pos_right _ zero_lt_one
  refine ⟨(γ - Φ 0) * K 0 γ / ψ γ,
    div_pos (mul_pos (sub_pos.mpr hγ) (hKpos γ hγ)) (hψpos γ hγ), ?_⟩
  intro β hβ
  have h := hCross0 β γ (hΦ0.trans_lt hβ) (hΦ0.trans_lt hγ)
  field_simp [(hψpos γ hγ).ne', (sub_pos.mpr hβ).ne']
  linear_combination h
