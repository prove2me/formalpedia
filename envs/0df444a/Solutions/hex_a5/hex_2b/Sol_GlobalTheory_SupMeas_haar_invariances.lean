-- Prove2me | solution 1 for GlobalTheory.SupMeas.haar_invariances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:53.734906+00:00
-- url     : https://prove2.me/submissions/0198ce9c-4ff3-4f21-850e-63af190f844d

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariantStatement
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPartStatement
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtensionStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
import Definitions.hex_9d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureConjugationInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.SupMeas
namespace GlobalTheory.SupMeas
theorem _root_.solution {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (Γ : Subgroup K) [Countable Γ] (μ : Measure K) [μ.IsHaarMeasure] (E : Set K) (hE : IsFundamentalDomain Γ E μ)
    (h0 : μ E ≠ 0) (h1 : μ E ≠ ⊤) :
    (∀ g : K, MeasurePreserving (· * g) μ μ) ∧ MeasurePreserving (fun x : K => x⁻¹) μ μ ∧
    ∀ φ : K ≃* K, Continuous φ → Continuous φ.symm → (∀ γ ∈ Γ, φ γ ∈ Γ) → (∀ γ ∈ Γ, φ.symm γ ∈ Γ) →
      MeasurePreserving φ μ μ := by

  have key : ∀ f : K → K, Measurable f → ∀ c : NNReal, μ.map f = c • μ → IsFundamentalDomain Γ (f ⁻¹' E) μ →
      MeasurePreserving f μ μ := by
    intro f hf c e hF
    have h3 : μ.map f E = μ E := by
      rw [Measure.map_apply₀ hf.aemeasurable
        (hE.nullMeasurableSet.mono_ac (by rw [e]; exact Measure.smul_absolutelyContinuous))]
      exact hF.measure_eq hE
    have hc : ((c : NNReal) : ENNReal) = 1 := by
      rw [e, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h3
      calc ((c : NNReal) : ENNReal) = c * μ E / μ E := (ENNReal.mul_div_cancel_right h0 h1).symm
        _ = 1 := by rw [h3, ENNReal.div_self h0 h1]
    exact ⟨hf, by rw [e, ENNReal.coe_eq_one.1 hc, one_smul]⟩
  have hRI : ∀ g : K, MeasurePreserving (· * g) μ μ := by
    intro g
    have e := Measure.isMulLeftInvariant_eq_smul (μ.map (· * g)) μ
    have hq : Measure.QuasiMeasurePreserving (· * g) μ μ :=
      ⟨measurable_mul_const g, by rw [e]; exact Measure.smul_absolutelyContinuous⟩
    refine key _ (measurable_mul_const g) _ e ?_
    exact hE.preimage_of_equiv hq (e := id) Function.bijective_id fun γ x => by
      simp only [id, Subgroup.smul_def, smul_eq_mul, mul_assoc]
  haveI : μ.IsMulRightInvariant := ⟨fun g => (hRI g).map_eq⟩
  have hinv : μ.inv = μ := by
    have hc := Measure.isMulLeftInvariant_eq_smul μ.inv μ
    set c := μ.inv.haarScalarFactor μ
    have h2 : μ = (c ^ 2 : NNReal) • μ := by
      have : Measure.map Inv.inv (Measure.map Inv.inv μ) = (c ^ 2 : NNReal) • μ := by
        rw [← Measure.inv_def μ, hc, Measure.map_smul, ← Measure.inv_def μ, hc, smul_smul, pow_two]
      rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at this
      simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using this
    have h3 : ((c ^ 2 : NNReal) : ENNReal) = 1 := by
      have h4 := congrArg (fun ν : Measure K => ν E) h2
      simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h4
      calc ((c ^ 2 : NNReal) : ENNReal) = (c ^ 2 : NNReal) * μ E / μ E := (ENNReal.mul_div_cancel_right h0 h1).symm
        _ = 1 := by rw [← h4, ENNReal.div_self h0 h1]
    have h5 : c = 1 := by
      have : c ^ 2 = 1 := by exact_mod_cast h3
      exact (pow_eq_one_iff_of_nonneg (bot_le : (0 : NNReal) ≤ c) two_ne_zero).1 this
    rw [hc, h5, one_smul]
  refine ⟨hRI, ⟨measurable_inv, hinv⟩, ?_⟩
  intro φ hφ hφs hΓ hΓs
  haveI := MulEquiv.isHaarMeasure_map μ φ hφ hφs
  have e := Measure.isMulLeftInvariant_eq_smul (μ.map φ) μ
  have hq : Measure.QuasiMeasurePreserving φ μ μ :=
    ⟨hφ.measurable, by rw [e]; exact Measure.smul_absolutelyContinuous⟩
  refine key _ hφ.measurable _ e ?_
  refine hE.preimage_of_equiv hq (e := fun γ : Γ => (⟨φ.symm γ, hΓs γ γ.2⟩ : Γ))
    (Function.bijective_iff_has_inverse.2 ⟨fun γ => ⟨φ γ, hΓ γ γ.2⟩,
      fun γ => Subtype.ext (by simp), fun γ => Subtype.ext (by simp)⟩) fun γ x => ?_
  simp only [Subgroup.smul_def, smul_eq_mul, map_mul, MulEquiv.apply_symm_apply]
end GlobalTheory.SupMeas
