-- Prove2me | solution 1 for DecompCommonAgency.corollary_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:19.870395+00:00
-- url     : https://prove2.me/submissions/835b7be0-2d40-4295-970d-1dc7e9f9c4db

import Mathlib
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution {r : ℕ} (B : BundlingModel r) (b0 b0' : Bundle r)
    (hincreasing : ∀ q : Bundle r × Bundle r,
      StrictMonoOn (B.gross q) (Icc B.lower B.upper))
    (hproper : bundleComplement b0 ⊂ b0')
    (hupper : B.gross (b0, bundleComplement b0) B.upper < B.gross (b0, b0') B.upper)
    (hfirst : ∀ b1 : Bundle r,
      MDStar B b1 ∧
      (∀ b, virtualSurplus B (b1, b) B.lower ≤
        virtualSurplus B (b1, bundleComplement b1) B.lower) ∧
      (∀ b, virtualSurplus B (b1, b) B.lower =
          virtualSurplus B (b1, bundleComplement b1) B.lower →
        b = bundleComplement b1) ∧
      (∀ b, ¬ bundleComplement b1 ⊆ b →
        B.gross (b1, b) B.upper < B.gross (b1, bundleComplement b1) B.upper))
    (hsecond : ∀ b2 : Bundle r, ∀ t ∈ Icc B.lower B.upper,
      (∀ b, B.gross (b, b2) t ≤ B.gross (bundleComplement b2, b2) t) ∧
      (∀ b, virtualSurplus B (b, b2) t ≤
        virtualSurplus B (bundleComplement b2, b2) t) ∧
      StrictMonoOn (virtualSurplus B (bundleComplement b2, b2))
        (Icc B.lower B.upper))
    (hintegrable : ∀ b : Bundle r,
      Integrable (fun t => virtualSurplus B (b, bundleComplement b) t) B.prior)
    (hexante : ∀ b', b' ⊂ b0 →
      ∫ t, virtualSurplus B (b', bundleComplement b') t ∂B.prior ≤
        ∫ t, virtualSurplus B (b0, bundleComplement b0) t ∂B.prior) :
    ∃ p : ℝ, ∃ M : Finset (Contract r),
      IsBundlingP2IInduced B {(b0, p)} M ∧ 2 ≤ M.card := by
  letI := B.prior_probability
  have hu : B.upper ∈ Icc B.lower B.upper := ⟨B.lower_le_upper, le_rfl⟩
  have htop : B.prior (Iic B.upper) = 1 := le_antisymm prob_le_one <| by
    rw [← B.prior_supported]
    exact measure_mono Icc_subset_Iic_self
  have hm : IsLocalMax B.F B.upper := by
    apply Eventually.of_forall
    intro x
    change B.F x ≤ B.F B.upper
    rw [B.cdf_eq, B.cdf_eq, htop]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact ((B.density_pos _ hu).ne' (hm.hasDerivAt_eq_zero (B.density_deriv _ hu))).elim
