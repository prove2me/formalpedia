-- Prove2me | solution 1 for GlobalTheory.StrictHensel.henselian_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:01.015828+00:00
-- url     : https://prove2.me/submissions/bd2217d2-d5c7-4352-981b-1dece3cb1b4f

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.StrictHensel
namespace GlobalTheory.StrictHensel
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R]
    (H : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime],
      q.comap (algebraMap R A) = maximalIdeal R →
        ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q) :
    HenselianLocalRing R := by
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  let P : StandardEtalePair R := ⟨f, hf, derivative f, 1, 0, 1, by simp⟩
  have e : ∀ p : R[X], aeval (residue R a₀) p = residue R (p.eval a₀) := fun p => by
    rw [← ResidueField.algebraMap_eq]; exact aeval_algebraMap_apply_eq_algebraMap_eval _ _
  have hP : P.HasMap (residue R a₀) := by
    refine ⟨?_, ?_⟩
    · change aeval (residue R a₀) f = 0
      rw [e]; exact (residue_eq_zero_iff _).mpr h₁
    · change IsUnit (aeval (residue R a₀) (derivative f))
      rw [e]; exact h₂.map (residue R)
  let ψ := P.lift (residue R a₀) hP
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hq : (RingHom.ker ψ).comap (algebraMap R P.Ring) = maximalIdeal R := by
    ext r
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, ResidueField.algebraMap_eq,
      residue_eq_zero_iff]
  obtain ⟨s, hs⟩ := H P.Ring (RingHom.ker ψ) hq
  refine ⟨s P.X, ?_, ?_⟩
  · have h := (P.hasMap_X.map s).1
    simpa [P, IsRoot, coe_aeval_eq_eval] using h
  · have hmem : P.X - algebraMap R P.Ring a₀ ∈ RingHom.ker ψ := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, ResidueField.algebraMap_eq]
      simp [ψ]
    rw [← hs, Ideal.mem_comap] at hmem
    simpa using hmem
end GlobalTheory.StrictHensel
