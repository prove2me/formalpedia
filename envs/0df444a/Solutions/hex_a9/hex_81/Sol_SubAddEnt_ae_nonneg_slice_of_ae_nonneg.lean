-- Prove2me | solution 1 for SubAddEnt.ae_nonneg_slice_of_ae_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:15:37.89736+00:00
-- url     : https://prove2.me/submissions/90859574-33ce-4010-8eb0-4570fff1c91b

import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[μˢ] f) :
    ∀ᵐ x ∂μˢ, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y) := by
  -- The map (x, y) ↦ update x i y pushes forward μˢ × (μs i) to μˢ
  -- So if f ≥ 0 a.e. on μˢ, then f ∘ update ≥ 0 a.e. on μˢ × (μs i)
  have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
             (μˢ.prod (μs i)) μˢ := by
    constructor
    · exact measurable_update' (a := i)
    · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
        (measurable_update' (a := i)).comp measurable_swap
      calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
            (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
            rw [Measure.prod_swap]
        _ = μˢ := map_update_prod_pi i
  -- Transfer the a.e. condition through the measure-preserving map
  have hprod_ae : ∀ᵐ p ∂(μˢ.prod (μs i)), 0 ≤ f (Function.update p.1 i p.2) := by
    -- Direct proof: preimage of null set under measure-preserving map is null
    -- hf_nn: μˢ {z | ¬(0 ≤ f z)} = 0
    have h_null : μˢ {z | ¬(0 ≤ f z)} = 0 := ae_iff.mp hf_nn
    have h_preimage : (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) ⁻¹' {z | ¬(0 ≤ f z)} =
                      {p | ¬(0 ≤ f (Function.update p.1 i p.2))} := rfl
    rw [ae_iff]
    show (μˢ.prod (μs i)) {p | ¬(0 ≤ f (Function.update p.1 i p.2))} = 0
    rw [← h_preimage]
    -- Use measure_preimage: for measure-preserving f, μa(f⁻¹'(s)) = μb(s) when s is null-measurable
    have hs_null_meas : NullMeasurableSet {z | ¬(0 ≤ f z)} μˢ :=
      NullMeasurableSet.of_null h_null
    rw [hmp.measure_preimage hs_null_meas]
    exact h_null
  -- By Fubini (ae_ae_of_ae_prod), this gives the desired a.e. a.e. property
  exact Measure.ae_ae_of_ae_prod hprod_ae
end SubAddEnt
