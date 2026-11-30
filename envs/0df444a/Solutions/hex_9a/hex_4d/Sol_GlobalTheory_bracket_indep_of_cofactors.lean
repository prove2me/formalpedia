-- Prove2me | solution 1 for GlobalTheory.bracket_indep_of_cofactors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:18.518573+00:00
-- url     : https://prove2.me/submissions/21c286a7-8584-4fcc-9af8-de5781232840

import Mathlib
import Definitions.hex_fc.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KoszulSyzygyAntisymmetricCoefficientsStatement
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Theorems.hex_03.hex_a8.Thm_GlobalTheory_T_koszul_syzygy_antisymmetric_coefficients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module B M] (r : ℕ) (D : Fin r → B) (m : Fin r → M),
    (∀ i j, D j • m i = D i • m j) → ∀ G G' : Fin r → MvPolynomial (Fin r) A,
    ∑ i, X i * G i = ∑ i, X i * G' i →
    ∑ i, aeval D (G i) • m i = ∑ i, aeval D (G' i) • m i := by
  intro A B M _ _ _ _ _ r D m hDm G G' hGG'
  have h0 : ∑ i, X i * (fun i => G i - G' i) i = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hGG', sub_self]
  obtain ⟨H, hanti, hdiag, hG⟩ := GlobalTheory.T.koszul_syzygy_antisymmetric_coefficients A r (fun i => G i - G' i) h0
  have hG' : ∀ i, G i - G' i = ∑ j, X j * H i j := hG
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ i, aeval D (G i) • m i - aeval D (G' i) • m i
      = ∑ j, aeval D (H i j) • (D j • m i) := by
    intro i
    rw [← sub_smul, ← map_sub, hG' i, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_X, mul_comm, mul_smul]
  simp_rw [hterm]
  rw [← Finset.sum_product' (s := (univ : Finset (Fin r))) (t := univ)
    (f := fun i j => aeval D (H i j) • (D j • m i))]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    simp only
    rw [hanti j i, map_neg, neg_smul, (hDm i j).symm, add_neg_cancel]
  · rintro ⟨i, j⟩ _ hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    exact hne (by simp only [hdiag, map_zero, zero_smul])
  · intro p _
    simp
  · intro p _
    rfl
end GlobalTheory
