-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_uniform_buffer_band_clocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:36:59.259003+00:00
-- url     : https://prove2.me/submissions/488cac7b-cd5d-42f5-9fef-c0ca2e9db9a6

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_4e.hex_a6.Thm_AvramDividend_Classical_avram_locmoll_grid_band_clock_family
import Theorems.hex_d0.hex_cf.Thm_AvramDividend_Classical_postPaymentReserve_bounded_compact_horizon
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Clip the expanding upper-band clock at the given stop. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (H : ℝ≥0) (τ : Ω → ℝ≥0) (hτle : ∀ ω, τ ω ≤ H)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (δ : ℝ) (hδ : 0 < δ) (hδx : δ < x)
    (hfloor : ∀ ω t, t < τ ω → δ ≤ x+X.X t ω-rightLimit D t ω) :
    ∃ (R : ℕ → ℝ) (θ : ℕ → Ω → ℝ≥0),
      (∀ k, x < R k) ∧ (∀ k ω, θ k ω ≤ τ ω) ∧
      (∀ k ω t, t < θ k ω → x+X.X t ω-rightLimit D t ω ∈ Icc δ (R k)) ∧
      (∀ k, IsStoppingTime 𝓕.rightCont (fun ω => (θ k ω : WithTop ℝ≥0))) ∧
      (∀ ω, ∀ᶠ k in atTop, θ k ω = τ ω) := by
  let R (k : ℕ) := x+(k : ℝ)+1
  have hR : Monotone R := by
    intro a b hab
    have h : (a : ℝ) ≤ b := by exact_mod_cast hab
    dsimp [R]
    linarith
  obtain ⟨ψ,hψH,hψpre,hψstop,hψmono,hcover⟩ :=
    avram_locmoll_grid_band_clock_family X x D hD H (fun _ => δ) R
      (fun _ _ _ => le_rfl) hR
  let θ (k : ℕ) (ω : Ω) := min (τ ω) (ψ k ω)
  refine ⟨R,θ,?_,fun k ω => min_le_left _ _,?_,?_,?_⟩
  · intro k
    dsimp [R]
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  · intro k ω t ht
    exact hψpre k ω t (lt_of_lt_of_le ht (min_le_right _ _))
  · intro k
    simpa only [θ,WithTop.coe_min] using hτstop.min (hψstop k)
  · intro ω
    obtain ⟨b,hb⟩ := (postPaymentReserve_bounded_compact_horizon X x D hD ω H).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt (b-x)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkR : b ≤ R k := by
      have h : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp [R]
      linarith
    have hle : τ ω ≤ ψ k ω := by
      by_contra! h
      obtain ⟨t,ht1,ht2⟩ := exists_between h
      have htH := ht2.le.trans (hτle ω)
      have hh := hcover k ω t htH (fun s hs =>
        ⟨hfloor ω s (hs.trans_lt ht2),
          (hb ⟨s,⟨bot_le,hs.trans htH⟩,rfl⟩).trans hkR⟩)
      exact (not_lt_of_ge hh) ht1
    exact min_eq_left hle
