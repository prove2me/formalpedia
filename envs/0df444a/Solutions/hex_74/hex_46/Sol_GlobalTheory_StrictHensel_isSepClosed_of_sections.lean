-- Prove2me | solution 1 for GlobalTheory.StrictHensel.isSepClosed_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:07.707969+00:00
-- url     : https://prove2.me/submissions/b3c3c2b1-48d0-47b1-9a43-38af13afbbb2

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
    IsSepClosed (ResidueField R) := by
  refine IsSepClosed.of_exists_root _ fun g hm hirr hsep => ?_
  obtain ⟨f, hf, -, hfm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts g).2 (map_surjective _ residue_surjective g)) hm
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  let P : StandardEtalePair R := ⟨f, hfm, derivative f, 1, 0, 1, by simp⟩
  have e : ∀ p : R[X], aeval (AdjoinRoot.root g) p =
      AdjoinRoot.mk g (p.map (residue R)) := fun p => by
    rw [← AdjoinRoot.aeval_eq, ← ResidueField.algebraMap_eq, aeval_map_algebraMap]
  have hP : P.HasMap (AdjoinRoot.root g) := by
    refine ⟨?_, ?_⟩
    · change aeval (AdjoinRoot.root g) f = 0
      rw [e, hf, AdjoinRoot.mk_self]
    · change IsUnit (aeval (AdjoinRoot.root g) (derivative f))
      rw [e, ← derivative_map, hf, isUnit_iff_ne_zero, Ne, AdjoinRoot.mk_eq_zero]
      rintro ⟨c, hc⟩
      obtain ⟨a, b, hab⟩ := hsep
      exact hirr.not_isUnit (isUnit_of_dvd_one ⟨a + b * c, by rw [← hab, hc]; ring⟩)
  let ψ := P.lift (AdjoinRoot.root g) hP
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hq : (RingHom.ker ψ).comap (algebraMap R P.Ring) = maximalIdeal R := by
    ext r
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply R (ResidueField R) (AdjoinRoot g),
      map_eq_zero_iff _ (algebraMap (ResidueField R) (AdjoinRoot g)).injective,
      ResidueField.algebraMap_eq, residue_eq_zero_iff]
  obtain ⟨s, -⟩ := H P.Ring (RingHom.ker ψ) hq
  have ha : f.eval (s P.X) = 0 := by
    have h := (P.hasMap_X.map s).1
    simpa [P, coe_aeval_eq_eval] using h
  exact ⟨residue R (s P.X), by rw [← hf, eval_map, eval₂_hom, ha, map_zero]⟩
end GlobalTheory.StrictHensel
