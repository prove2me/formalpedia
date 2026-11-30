-- Prove2me | solution 1 for GlobalTheory.ImagDifferent.exists_local_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:47:18.912426+00:00
-- url     : https://prove2.me/submissions/5afa0b37-11be-41b8-bea8-6ec785e586b3

import Mathlib
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_9d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentLocalUnit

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
namespace GlobalTheory.ImagDifferent
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] (I : Ideal R)
    (hI : I ≠ ⊥) (v : HeightOneSpectrum R) :
    ∃ f ∈ I, f ≠ 0 ∧ ∃ s ∉ v.asIdeal, ∀ d ∈ I, ∃ c : R, s * d = f * c := by
  have hlt : ¬ I ≤ I * v.asIdeal := by
    intro h
    have h1 : I * v.asIdeal = I * ⊤ := by
      rw [Ideal.mul_top]; exact le_antisymm Ideal.mul_le_left h
    exact v.isPrime.ne_top (mul_left_cancel₀ hI h1)
  obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hlt
  have hdvd : I ∣ Ideal.span {f} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hf)
  obtain ⟨J, hJ⟩ := hdvd
  have hJv : ¬ J ≤ v.asIdeal := by
    intro h
    apply hf'
    have : f ∈ I * J := hJ ▸ Ideal.mem_span_singleton_self f
    exact Ideal.mul_mono_right h this
  obtain ⟨s, hs, hs'⟩ := SetLike.not_le_iff_exists.1 hJv
  refine ⟨f, hf, fun h => hf' (h ▸ zero_mem _), s, hs', fun d hd => ?_⟩
  have : d * s ∈ Ideal.span {f} := hJ ▸ Ideal.mul_mem_mul hd hs
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
  exact ⟨c, by rw [mul_comm, hc]⟩
end GlobalTheory.ImagDifferent
