-- Prove2me | solution 1 for GlobalTheory.fundamentalDomain_translate_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:26.721806+00:00
-- url     : https://prove2.me/submissions/b97bae58-ecdd-47eb-9247-af466e561b08

import Mathlib
import Definitions.hex_09.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory
theorem _root_.solution {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (Q : Subgroup G) (𝓓 : Set G) (m : G) : IsFundamentalDomain Q 𝓓 μ → IsFundamentalDomain (Q.map (MulAut.conj m⁻¹).toMonoidHom) ((fun g => m⁻¹ * g) '' 𝓓) μ ∧ ∀ φ : G → ENNReal, ∫⁻ g in 𝓓, φ (m⁻¹ * g) ∂μ = ∫⁻ g in (fun g => m⁻¹ * g) '' 𝓓, φ g ∂μ := by
  intro h
  have hmp : MeasurePreserving (fun g => m⁻¹ * g) μ μ := measurePreserving_mul_left μ m⁻¹
  refine ⟨?_, fun φ => hmp.setLIntegral_comp_emb (measurableEmbedding_mulLeft m⁻¹) φ 𝓓⟩
  let e : Q.map (MulAut.conj m⁻¹).toMonoidHom ≃ Q :=
    (Subgroup.equivMapOfInjective Q (MulAut.conj m⁻¹).toMonoidHom (MulAut.conj m⁻¹).injective).symm.toEquiv
  have hq : Measure.QuasiMeasurePreserving (Equiv.mulLeft m⁻¹).symm μ μ := by
    have : MeasurePreserving (fun g => m * g) μ μ := measurePreserving_mul_left μ m
    simpa [Equiv.mulLeft_symm] using this.quasiMeasurePreserving
  have := h.image_of_equiv (Equiv.mulLeft m⁻¹) hq e ?_
  · simpa using this
  · intro γ x
    obtain ⟨γ, hγ⟩ := γ
    obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.mp hγ
    have he : e ⟨_, hγ⟩ = ⟨q, hq⟩ :=
      (Subgroup.equivMapOfInjective Q (MulAut.conj m⁻¹).toMonoidHom (MulAut.conj m⁻¹).injective).symm_apply_eq.mpr rfl
    show m⁻¹ * ((e ⟨_, hγ⟩ : G) * x) = (MulAut.conj m⁻¹ q) * (m⁻¹ * x)
    rw [he]
    simp [mul_assoc]
end GlobalTheory
