-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_uniform_step_approximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:05.332951+00:00
-- url     : https://prove2.me/submissions/396a4abe-c93f-4736-a14c-c140c01b7d55

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Theorems.hex_92.hex_0f.Thm_UnitaryProducts_Regulated_translate_to_zero
public import Theorems.hex_69.hex_34.Thm_UnitaryProducts_exists_pieces_of_regulated
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H : ℝ → 𝕄} {a b ε : ℝ}
    (hab : a ≤ b) (hH : Regulated H a b) (hε : 0 < ε) :
    ∃ (m : ℕ) (τ c : ℕ → ℝ) (K : ℝ → 𝕄),
      (∀ j, 0 < τ j) ∧ a + switchTime τ m = b ∧
      (∀ j < m, c j ∈ Icc a b) ∧
      (∀ j < m, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
        K t = H (c j)) ∧
      (∀ j ≤ m, K (a + switchTime τ j) = H (a + switchTime τ j)) ∧
      (∀ t ∈ Icc a b, ‖H t - K t‖ < ε) := by
  classical
  obtain ⟨m, τ, c, hτ, hend, hc, he⟩ :=
    exists_pieces_of_regulated (sub_nonneg.mpr hab) hH.translate_to_zero (half_pos hε)
  let P := fun t j ↦ j < m ∧ t - a ∈ Ioo (switchTime τ j) (switchTime τ (j + 1))
  let K : ℝ → 𝕄 := fun t ↦ if h : ∃ j, P t j then H (c h.choose + a) else H t
  refine ⟨m, τ, fun j ↦ c j + a, K, hτ, by linarith, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hlo, hhi⟩ := hc j hj
    exact ⟨by linarith, by linarith⟩
  · intro j hj t ht
    have ht' : t - a ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp : ∃ i, P t i := ⟨j, hj, ht'⟩
    have hi : hp.choose = j := piece_index_unique (fun i ↦ (hτ i).le) hp.choose_spec.2 ht'
    simp only [K, dif_pos hp, hi]
  · intro j hj
    have hn : ¬ ∃ i, P (a + switchTime τ j) i := by
      rintro ⟨i, -, hi⟩
      simp only [add_sub_cancel_left] at hi
      have hm := switchTime_mono (fun k ↦ (hτ k).le)
      by_cases hij : j ≤ i
      · exact (not_lt_of_ge (hm hij)) hi.1
      · exact (not_lt_of_ge (hm (by omega : i + 1 ≤ j))) hi.2
    exact dif_neg hn
  · intro t ht
    by_cases hp : ∃ j, P t j
    · rw [show K t = H (c hp.choose + a) from dif_pos hp]
      have h := he hp.choose hp.choose_spec.1 (t - a) hp.choose_spec.2
      simp only [sub_add_cancel] at h
      exact h.trans_lt (by linarith)
    · rw [show K t = H t from dif_neg hp, sub_self, norm_zero]
      exact hε
end UnitaryProducts.Prose
