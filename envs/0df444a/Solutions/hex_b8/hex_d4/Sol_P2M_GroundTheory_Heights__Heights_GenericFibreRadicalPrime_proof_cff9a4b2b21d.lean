-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GenericFibreRadicalPrime_proof_cff9a4b2b21d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:59:19.272254+00:00
-- url     : https://prove2.me/submissions/eb09e5ed-0459-4359-91de-930e2810d5dc

import Mathlib
import Definitions.hex_28.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGenericFibreRadicalPrime
import Definitions.hex_21.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StGenericFibreTor
import Definitions.hex_f2.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHypersurfacePresentation
import Definitions.hex_29.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PGenericFibreRadicalPrime
import Theorems.hex_21.hex_36.Thm_P2M_GroundTheory_Heights__Heights_fibreMap_eval__aeval_d46a46815112
import Theorems.hex_b2.hex_96.Thm_P2M_GroundTheory_Heights__Heights_exists_pow_mul_sub_eval__mem_a87e3b5542f1
import Theorems.hex_14.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_dvd_of_eval__mem_fibre_bf23f9997b48
import Theorems.hex_91.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Monic_dvd_of_dvd_C_pow_mul_pow_15cde19839a2
import Theorems.hex_52.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_mem_map_of_mul_mem_map_84f21a973d11

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace GenericFibreRadicalPrime
theorem _root_.solution (hT : GenericFibreTor.Statement)
    (hP : HypersurfacePresentation.Statement) : GenericFibreRadicalPrime.Statement := by
  intro σ _ ι _ K hK
  classical
  have hs : ∀ t : σ → ℂ, Function.Surjective (eval t : MvPolynomial σ ℂ →+* ℂ) := fun t c => ⟨C c, eval_C c⟩
  by_cases h0 : ∃ s : MvPolynomial σ ℂ, C s ∈ K ∧ s ≠ 0
  · obtain ⟨s, hsK, hs0⟩ := h0
    refine ⟨s, hs0, fun t ht => ?_⟩
    have hu : IsUnit (MvPolynomial.map (eval t) (C s : MvPolynomial ι (MvPolynomial σ ℂ))) := by
      rw [MvPolynomial.map_C]
      exact (Ne.isUnit ht).map C
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsK) hu]
    exact fun _ _ => Submodule.mem_top
  push Not at h0
  obtain ⟨d, y, θ, m, D, q, u, v, hm, hD, huv, hker, hq⟩ := hP σ ι K hK h0
  have hb : aeval y D ∉ K := by
    intro hb
    have hdvd : m ∣ Polynomial.C D := (hker _).1 (by simpa using hb)
    have hdeg : m.natDegree = 0 := by
      have := Polynomial.natDegree_le_of_dvd hdvd (by simpa using hD)
      rw [Polynomial.natDegree_C] at this
      omega
    have h1 : m = 1 := hm.natDegree_eq_zero.1 hdeg
    exact hK.ne_top ((Ideal.eq_top_iff_one K).2 (by simpa using (hker 1).2 (by rw [h1])))
  obtain ⟨F₁, hF₁, hF₁t⟩ := hT σ ι (K ⊔ Ideal.span {aeval y D})
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 hD
  refine ⟨F₁ * D.coeff μ, mul_ne_zero hF₁ hμ, fun t ht => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ht
  obtain ⟨ht₁, ht₂⟩ := ht
  set φ : MvPolynomial ι (MvPolynomial σ ℂ) →+* MvPolynomial ι ℂ := MvPolynomial.map (eval t)
  set ψ : MvPolynomial (Fin d) (MvPolynomial σ ℂ) →+* MvPolynomial (Fin d) ℂ := MvPolynomial.map (eval t)
  have hφ : Function.Surjective φ := MvPolynomial.map_surjective _ (hs t)
  have hψD : ψ D ≠ 0 := by
    intro h0'
    apply ht₂
    have := congrArg (MvPolynomial.coeff μ) h0'
    simpa [ψ, MvPolynomial.coeff_map] using this

  have hnzd : ∀ (k : ℕ) (g : MvPolynomial ι ℂ), φ (aeval y D) ^ k * g ∈ K.map φ → g ∈ K.map φ := by
    intro k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      refine ih g (mem_map_of_mul_mem_map φ hφ K hK _ hb (hF₁t t ht₁) _ ?_)
      rw [pow_succ] at hg
      simpa [mul_assoc, mul_comm, mul_left_comm] using hg
  intro g ⟨N, hgN⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [(Ideal.eq_top_iff_one (K.map φ)).2 (by simpa using hgN)]
    exact Submodule.mem_top
  obtain ⟨G, rfl⟩ := hφ g
  obtain ⟨e, H, hH⟩ := exists_pow_mul_sub_eval₂_mem K y θ D q hq G
  set evt := Polynomial.eval₂ (aeval (R := ℂ) fun j => φ (y j)).toRingHom (φ θ)
  have h1 : φ (aeval y D) ^ e * φ G - evt (H.map ψ) ∈ K.map φ := by
    have := Ideal.mem_map_of_mem φ hH
    rwa [map_sub, map_mul, map_pow, fibreMap_eval₂_aeval] at this
  have h2 : evt (H.map ψ ^ N) ∈ K.map φ := by
    have hdv := sub_dvd_pow_sub_pow (φ (aeval y D) ^ e * φ G) (evt (H.map ψ)) N
    have h3 : (φ (aeval y D) ^ e * φ G) ^ N - evt (H.map ψ) ^ N ∈ K.map φ :=
      Ideal.mem_of_dvd _ hdv h1
    have h4 : (φ (aeval y D) ^ e * φ G) ^ N ∈ K.map φ := by
      rw [mul_pow]
      exact Ideal.mul_mem_left _ _ hgN
    have h5 := Ideal.sub_mem _ h4 h3
    rw [sub_sub_cancel] at h5
    simpa [evt, Polynomial.eval₂_pow] using h5
  obtain ⟨e', he'⟩ := dvd_of_eval₂_mem_fibre K y θ m D q hker hq t _ h2
  have huv' : u.map ψ * m.map ψ + v.map ψ * Polynomial.derivative (m.map ψ) = Polynomial.C (ψ D) := by
    have := congrArg (Polynomial.map ψ) huv
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using this
  have hmh : m.map ψ ∣ H.map ψ :=
    Monic.dvd_of_dvd_C_pow_mul_pow (hm.map ψ) hψD huv' hN.ne' he'
  obtain ⟨s, hs'⟩ := hmh
  have hmK : evt (m.map ψ) ∈ K.map φ := by
    have := Ideal.mem_map_of_mem φ ((hker m).2 dvd_rfl)
    rwa [fibreMap_eval₂_aeval] at this
  have h6 : evt (H.map ψ) ∈ K.map φ := by
    rw [hs']
    simp only [evt, Polynomial.eval₂_mul]
    exact Ideal.mul_mem_right _ _ hmK
  exact hnzd e _ (by simpa using Ideal.add_mem _ h1 h6)
end GenericFibreRadicalPrime
end GroundTheory.Heights₂.Heights
