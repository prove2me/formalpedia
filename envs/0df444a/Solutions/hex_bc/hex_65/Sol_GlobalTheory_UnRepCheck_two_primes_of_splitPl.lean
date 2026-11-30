-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.two_primes_of_splitPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:22.978612+00:00
-- url     : https://prove2.me/submissions/04624344-219c-4320-a100-7daeb5dc094f

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution (c : E ≃ₐ[F] E) {v : HeightOneSpectrum (𝓞 F)} (h : SplitPl c v) :
    ∃ P Q : Ideal (𝓞 E), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ P.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
      Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
  obtain ⟨P, hP, hv, a, ha, b, hb, hbP⟩ := h
  refine ⟨P, P.comap (RingOfIntegers.mapRingHom (c : E →+* E)), hP, Ideal.comap_isPrime _ _, fun he => hbP ?_, hv, ?_⟩
  · have h1 : a ∈ P.comap (RingOfIntegers.mapRingHom (c : E →+* E)) := he ▸ ha
    have : RingOfIntegers.mapRingHom (c : E →+* E) a = b := RingOfIntegers.ext hb.symm
    rwa [Ideal.mem_comap, this] at h1
  · rw [← hv, Ideal.comap_comap]
    congr 1
    ext x
    exact c.commutes (x : F)
end GlobalTheory.UnRepCheck
