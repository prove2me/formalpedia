-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.splitPl_of_two_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:15.561945+00:00
-- url     : https://prove2.me/submissions/3ef6df3f-98fd-49f4-a2fc-c10227748caa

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
theorem _root_.solution [NumberField E] (c : E ≃ₐ[F] E) (hc : c ≠ 1) (h2 : Module.finrank F E = 2)
    {v : HeightOneSpectrum (𝓞 F)} {P Q : Ideal (𝓞 E)} (hP : P.IsPrime) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (h1 : P.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (h1' : Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) :
    SplitPl c v := by
  haveI : Algebra.IsQuadraticExtension F E := ⟨h2⟩
  haveI : IsGalois F E := inferInstance
  haveI : P.LiesOver v.asIdeal := ⟨h1.symm⟩
  haveI : Q.LiesOver v.asIdeal := ⟨h1'.symm⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P Q (E ≃ₐ[F] E)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  have hσc : σ = 1 ∨ σ = c := by
    by_contra hh
    push Not at hh
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).1 hcard
    exact hh.2 ((hy σ hh.1).trans (hy c hc).symm)
  rcases hσc with rfl | rfl
  · exact (hne (by simpa using hσ)).elim
  · refine ⟨P, hP, h1, ?_⟩
    by_contra hm
    have hle : Q ≤ P := by
      rw [← hσ]
      intro b hb
      by_contra hb'
      exact hm ⟨σ⁻¹ • b, Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hb, b,
        (congrArg (fun x : 𝓞 E => (x : E)) (smul_inv_smul σ b)).symm, hb'⟩
    have hQ0 : Q ≠ ⊥ := by
      rintro rfl
      exact v.ne_bot (by rw [← h1']; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
    exact hne ((hQ.isMaximal hQ0).eq_of_le hP.ne_top hle).symm
end GlobalTheory.UnRepCheck
