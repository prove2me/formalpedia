-- Prove2me | solution 1 for HardCoreBochner.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:20:48.554358+00:00
-- url     : https://prove2.me/submissions/ccf01aa3-705c-4910-9539-aab381258eff

import Definitions.hex_9f.hex_25.Def_HardCoreBochner_IsDownClosedLaw
import Definitions.hex_99.hex_87.Def_HardCoreBochner_gen
import Definitions.hex_60.hex_1a.Def_HardCoreBochner_pinGen

section
namespace HardCoreBochner

open scoped BigOperators

theorem chk_lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (hμ : IsDownClosedLaw μ) (v : V) (f : (V → Bool) → ℝ) (σ : V → Bool) (hσ : 0 < μ σ)
    (hv : σ v = false) :
    Dplus v (gen μ f) σ =
      pinGen μ v (Dplus v f) σ - Dplus v f σ +
        ∑ u, (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus u f σ := by
  have e3 : Function.update σ v false = σ := by rw [← hv]; simp
  have hr : rate μ v (Function.update σ v true) = 0 := by simp [rate]
  have e : Dplus v (gen μ f) σ = gen μ f (Function.update σ v true) - gen μ f σ := rfl
  have key : ∀ u ∈ Finset.univ.erase v,
      (rate μ u (Function.update σ v true) * Dplus u f (Function.update σ v true) +
        Dminus u f (Function.update σ v true)) -
      (rate μ u σ * Dplus u f σ + Dminus u f σ) =
      (rate μ u (Function.update σ v true) * Dplus u (Dplus v f) σ + Dminus u (Dplus v f) σ) +
        (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus u f σ := by
    intro u hu
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    simp only [Dplus, Dminus, Function.update_comm huv.symm]
    ring
  have hsum : ∑ u ∈ Finset.univ.erase v, (rate μ u (Function.update σ v true) * Dplus u f (Function.update σ v true) +
        Dminus u f (Function.update σ v true)) - ∑ u ∈ Finset.univ.erase v, (rate μ u σ * Dplus u f σ + Dminus u f σ) =
      ∑ u ∈ Finset.univ.erase v, (rate μ u (Function.update σ v true) * Dplus u (Dplus v f) σ + Dminus u (Dplus v f) σ) +
      ∑ u ∈ Finset.univ.erase v, (rate μ u (Function.update σ v true) - rate μ u σ) * Dplus u f σ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key, Finset.sum_add_distrib]
  rw [e]
  unfold gen pinGen
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have h1 : Dplus v f (Function.update σ v true) = 0 := by simp [Dplus]
  have h2 : Dminus v f (Function.update σ v true) = f σ - f (Function.update σ v true) := by
    simp [Dminus, e3]
  have h3 : Dminus v f σ = 0 := by simp [Dminus, e3]
  rw [hr, h1, h2, h3]
  have h4 : Dplus v f σ = f (Function.update σ v true) - f σ := rfl
  rw [h4]
  linarith [hsum]

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_lemma_2_2 := @HardCoreBochner.chk_lemma_2_2
