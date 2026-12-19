-- Prove2me | solution 1 for Gaps246.enlarged_mass_upper_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T05:53:04.466145+00:00
-- url     : https://prove2.me/submissions/7c576bc4-301b-42a0-a526-811d637a2222

import Theorems.hex_f6.hex_e9.Thm_Gaps246_enlarged_mass_crt_error
import Theorems.hex_1e.hex_c5.Thm_Gaps246_enlarged_coeff_error_50
import Theorems.hex_ad.hex_f1.Thm_Gaps246_enlarged_quadratic_form_50
import Definitions.hex_bb.hex_01.Def_PG246_MassForm
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus

theorem solution
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (F : EuclideanSpace ℝ (Fin 50) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) F)
    (hs : Function.support F ⊆ enlargedSimplex 50 ε)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2)) :
    ∃ A T : ℝ,
    ∀ N : ℕ, T ≤ (N : ℝ) → ∀ v : ZMod (W N),
      (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
      S₁ h (PG246Weights.lambdaEps 50 N δ θ ε F) N v ≤
        PG246Weights.scale 50 N δ θ * (∫ x in enlargedSimplex 50 ε, (F x) ^ 2) +
        A * PG246Weights.scale 50 N δ θ / D₀ (N : ℝ) := by
  obtain ⟨T₀, h₀⟩ := Gaps246.enlarged_mass_crt_error h hm.injective
  obtain ⟨B, T₁, h₁⟩ := Gaps246.enlarged_coeff_error_50 ε θ δ he ht.1 hr hd F hf.continuous hs
  obtain ⟨A, T₂, h₂⟩ := Gaps246.enlarged_quadratic_form_50 ε θ he he1 ht hh hr F hf hs δ hd
  refine ⟨A+B, max T₀ (max T₁ T₂), ?_⟩
  intro N hN v _
  obtain ⟨hn₀, hn⟩ := max_le_iff.mp hN
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  have he' := (abs_le.mp (h₀ N hn₀ v δ θ ε F)).2.trans (h₁ N hn₁)
  exact (sub_le_iff_le_add.mp he').trans ((add_le_add le_rfl (h₂ N hn₂)).trans_eq (by ring))
