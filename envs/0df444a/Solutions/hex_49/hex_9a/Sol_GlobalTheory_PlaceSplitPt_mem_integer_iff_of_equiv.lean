-- Prove2me | solution 1 for GlobalTheory.PlaceSplitPt.mem_integer_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:15:19.012992+00:00
-- url     : https://prove2.me/submissions/e49eb07b-9ee1-410a-ac7c-042cf3fd003a

import Mathlib
set_option maxHeartbeats 400000

open MeasureTheory IsDedekindDomain NumberField Matrix
open ValuativeRel
noncomputable section
open Filter Topology
variable {K K' : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

lemma key_dir {K K' : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    (σ : K ≃+* K') (h2 : Continuous σ.symm) (a : K) (ha : a ∈ 𝒪[K]) : σ a ∈ 𝒪[K'] := by
  by_contra hcon
  rw [Valuation.mem_integer_iff] at ha hcon
  rw [not_le] at hcon
  have hx0 : σ a ≠ 0 := by
    intro h
    rw [h, map_zero] at hcon
    exact absurd hcon (by simp)
  have ha0 : a ≠ 0 := by
    intro h; apply hx0; rw [h, map_zero]
  set b : K' := (σ a)⁻¹ with hb
  have hvb : valuation K' b < 1 := by
    rw [hb, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hcon
  have hvb0 : valuation K' b ≠ 0 := by
    rw [hb, map_inv₀]
    simp [hx0]
  have hT : Tendsto (fun n : ℕ => b ^ n) atTop (𝓝 0) := by
    rw [(IsValuativeTopology.hasBasis_nhds_zero K').tendsto_right_iff]
    intro γ _
    have hpos : 0 < valuation K' b := zero_lt_iff.mpr hvb0
    obtain ⟨n, hn⟩ := MulArchimedean.arch ((γ : ValueGroupWithZero K')⁻¹) (one_lt_inv_iff₀.mpr ⟨hpos, hvb⟩)
    rw [Filter.eventually_atTop]
    refine ⟨n + 1, fun m hm => ?_⟩
    show valuation K' (b ^ m) < γ
    rw [map_pow]
    have hγ : (0 : ValueGroupWithZero K') < γ := by simp
    have hpn : 0 < (valuation K' b) ^ n := pow_pos hpos n
    have h0 : (valuation K' b) ^ n ≤ γ := by
      have e : ((valuation K' b)⁻¹) ^ n = ((valuation K' b) ^ n)⁻¹ := by rw [inv_pow]
      rw [e] at hn
      exact (inv_le_inv₀ hγ hpn).mp hn
    have h1 : (valuation K' b) ^ (n + 1) < γ := by
      rw [pow_succ]
      calc (valuation K' b) ^ n * valuation K' b < (valuation K' b) ^ n * 1 :=
            mul_lt_mul_of_pos_left hvb hpn
        _ ≤ γ := by rw [mul_one]; exact h0
    exact lt_of_le_of_lt (pow_le_pow_of_le_one hpos.le hvb.le hm) h1
  have hS : Tendsto (fun n : ℕ => σ.symm (b ^ n)) atTop (𝓝 0) := by
    have := (h2.tendsto 0).comp hT
    simpa [Function.comp_def] using this
  have hSa : ∀ n : ℕ, σ.symm (b ^ n) = (a⁻¹) ^ n := by
    intro n
    rw [map_pow, hb, map_inv₀, RingEquiv.symm_apply_apply]
  obtain ⟨r, hr0, hr1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  have hr0' : valuation K r ≠ 0 := by simpa using hr0
  have hev := (IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff.mp hS (Units.mk0 (valuation K r) hr0') trivial
  obtain ⟨n, hn⟩ := (Filter.eventually_atTop.mp hev)
  have hn' := hn n le_rfl
  simp only [Set.mem_ofPred_eq] at hn'
  rw [hSa] at hn'
  have hapos : 0 < valuation K a := zero_lt_iff.mpr (by simpa using ha0)
  have h1 : 1 ≤ (valuation K a)⁻¹ := (one_le_inv₀ hapos).mpr ha
  have h2' : 1 ≤ ((valuation K a)⁻¹) ^ n := one_le_pow₀ h1
  rw [map_pow, map_inv₀] at hn'
  have : valuation K r < 1 := hr1
  exact absurd (lt_of_le_of_lt h2' hn') (not_lt.mpr this.le)

theorem solution (σ : K ≃+* K') (h1 : Continuous σ) (h2 : Continuous σ.symm) (a : K) :
    a ∈ 𝒪[K] ↔ σ a ∈ 𝒪[K'] := by
  constructor
  · exact key_dir σ h2 a
  · intro h
    have := key_dir σ.symm h1 (σ a) h
    simpa using this
