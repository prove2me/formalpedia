-- Prove2me | solution 1 for GlobalTheory.ImagDifferent.exists_imag_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:18.995745+00:00
-- url     : https://prove2.me/submissions/e260539d-91d2-458a-9f8b-b5f54c502538

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit
import Theorems.hex_f3.hex_84.Thm_GlobalTheory_ImagDifferent_exists_sub_notMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b7.hex_31.Thm_GlobalTheory_SnMass_SkewVol_cm_sigma_ne_id
import Theorems.hex_59.hex_a4.Thm_GlobalTheory_SnMass_SkewVol_mem_range_of_cm_fixed
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.ImagDifferent
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ImagDifferent
theorem _root_.solution (σ : E →ₐ[F] E) (h : IsCMExt F E σ) [Algebra.Unramified (𝓞 F) (𝓞 E)]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ y : 𝓞 E, σ (y : E) = -(y : E) ∧ ∃ s ∉ v.asIdeal, algebraMap (𝓞 F) (𝓞 E) s = y * y := by
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [h.2.2.2, h.2.2.2, star_star]
  let g : 𝓞 E →ₐ[𝓞 F] 𝓞 E :=
    { RingOfIntegers.mapRingHom (σ : E →+* E) with
      commutes' := fun r => by
        apply RingOfIntegers.ext
        exact σ.commutes (r : F) }
  have hgc : ∀ x : 𝓞 E, ((g x : 𝓞 E) : E) = σ x := fun x => rfl
  have hg : ∃ x, g x ≠ x := by
    by_contra hcon
    push_neg at hcon
    apply GlobalTheory.SnMass.SkewVol.cm_sigma_ne_id h
    ext z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) z
    have ha := hgc a
    have hb := hgc b
    rw [hcon] at ha hb
    rw [map_div₀, AlgHom.id_apply]
    exact congrArg₂ (· / ·) ha.symm hb.symm
  haveI := v.isMaximal
  obtain ⟨w, hw, hwv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 E) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))]; exact bot_le)
  obtain ⟨x, hx⟩ := exists_sub_notMem g hg w hw.ne_top
  have hy : σ ((x - g x : 𝓞 E) : E) = -((x - g x : 𝓞 E) : E) := by
    have : ((x - g x : 𝓞 E) : E) = (x : E) - σ x := by rw [← hgc]; rfl
    rw [this, map_sub, hσσ]; ring
  set y := x - g x
  refine ⟨y, hy, ?_⟩
  obtain ⟨n, hn⟩ := GlobalTheory.SnMass.SkewVol.mem_range_of_cm_fixed h (x := (y : E) * y)
    (by rw [map_mul, hy]; ring)
  have hint : IsIntegral ℤ n := by
    rw [← isIntegral_algHom_iff ((algebraMap F E).toIntAlgHom) (algebraMap F E).injective]
    show IsIntegral ℤ (algebraMap F E n)
    rw [hn]
    exact y.2.mul y.2
  have he : algebraMap (𝓞 F) (𝓞 E) ⟨n, hint⟩ = y * y := by
    apply RingOfIntegers.ext
    exact hn
  refine ⟨⟨n, hint⟩, fun hs => ?_, he⟩
  rw [← hwv] at hs
  have hs' : y * y ∈ w := he ▸ Ideal.mem_comap.1 hs
  exact (hw.isPrime.mem_or_mem hs').elim hx hx
end GlobalTheory.ImagDifferent
