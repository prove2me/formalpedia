-- Prove2me | solution 1 for DeGiorgi.superlevel_measureReal_le_integral_posPart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:22.583913+00:00
-- url     : https://prove2.me/submissions/2b1a6016-5e78-4a54-a368-94d0df8e1ee1

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_46.hex_6c.Thm_DeGiorgi_positivePartSub_sq_ge_gap_sq_of_lt
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section WeightedPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_const_weakGrad
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (c : ℝ) (x : E) :
    (hu.sub_const hΩ c).weakGrad x = hu.weakGrad x := rfl
omit [NeZero d] in
@[simp] private lemma MemW1pWitness.sub_weakGrad
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω)
    (x : E) :
    (hu.sub hv).weakGrad x = hu.weakGrad x - hv.weakGrad x := rfl
end WeightedPDE
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {θ lam : ℝ}
    (hθl : θ < lam)
    (hint : Integrable (fun x => |positivePartSub u θ x| ^ 2) μ) :
    μ.real {x | lam < u x} ≤
      ((lam - θ) ^ 2)⁻¹ * ∫ x, |positivePartSub u θ x| ^ 2 ∂μ := by
  let f : α → ℝ := fun x => |positivePartSub u θ x| ^ 2
  let ε : ℝ := (lam - θ) ^ 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith
  have hf_nonneg : 0 ≤ᵐ[μ] f := by
    refine Filter.Eventually.of_forall ?_
    intro x
    dsimp [f]
    positivity
  have hmarkov :
      ε * μ.real {x | ε ≤ f x} ≤ ∫ x, f x ∂μ := by
    simpa [f, ε] using
      (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) hf_nonneg hint ε)
  have hsubset : {x | lam < u x} ⊆ {x | ε ≤ f x} := by
    intro x hx
    dsimp [f, ε]
    exact positivePartSub_sq_ge_gap_sq_of_lt hθl hx
  have hmono : μ.real {x | lam < u x} ≤ μ.real {x | ε ≤ f x} := by
    exact measureReal_mono hsubset
  have hmain : ε * μ.real {x | lam < u x} ≤ ∫ x, f x ∂μ := by
    calc
      ε * μ.real {x | lam < u x} ≤ ε * μ.real {x | ε ≤ f x} := by
        gcongr
      _ ≤ ∫ x, f x ∂μ := hmarkov
  have hdiv : μ.real {x | lam < u x} ≤ (∫ x, f x ∂μ) / ε := by
    refine (le_div_iff₀ hε_pos).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
  simpa [div_eq_mul_inv, f, ε, mul_comm, mul_left_comm, mul_assoc] using hdiv
end DeGiorgi
