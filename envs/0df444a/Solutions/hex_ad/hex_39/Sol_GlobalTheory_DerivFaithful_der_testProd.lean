-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.der_testProd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:35:35.844771+00:00
-- url     : https://prove2.me/submissions/87adc70e-b768-40bd-9f89-47c299751815

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_DerivFaithful_testProd_mem_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
theorem solution [DecidableEq ι] (D : A →ₗ[ℂ] A) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ j, χ (a j) = 0) (k : ι)
    (hδ : ∀ j, χ (D (a j)) = if k = j then 1 else 0) (β : Multiset ι) :
    D (testProd a β) - algebraMap ℂ A (β.count k) * testProd a (β.erase k)
      ∈ (RingHom.ker χ) ^ (Multiset.card β) := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons b β ih =>
    set I := RingHom.ker χ
    set c : ℂ := if k = b then 1 else 0 with hc
    set r := D (a b) - algebraMap ℂ A c with hr
    set s := D (testProd a β) - algebraMap ℂ A (β.count k) * testProd a (β.erase k) with hs
    have hrI : r ∈ I := by simp [I, RingHom.mem_ker, hr, hδ b, c]
    have haI : a b ∈ I := by simpa [I, RingHom.mem_ker] using ha b
    have hxβ := testProd_mem_pow χ a ha β
    have key : D (testProd a (b ::ₘ β)) - algebraMap ℂ A ((b ::ₘ β).count k) * testProd a ((b ::ₘ β).erase k)
        = r * testProd a β + a b * s := by
      have e1 : testProd a (b ::ₘ β) = a b * testProd a β := by simp [testProd]
      rw [e1, hD]
      by_cases hkb : k = b
      · subst hkb
        have hc1 : c = 1 := by simp [c]
        rw [Multiset.count_cons_self, Multiset.erase_cons_head, hr, hs, hc1]
        by_cases hmem : k ∈ β
        · have e2 : testProd a β = a k * testProd a (β.erase k) := by
            conv_lhs => rw [← Multiset.cons_erase hmem]
            simp [testProd]
          rw [e2]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
        · rw [Multiset.count_eq_zero.mpr hmem]; simp; ring
      · have hc0 : c = 0 := by simp [c, hkb]
        rw [Multiset.count_cons_of_ne hkb, Multiset.erase_cons_tail _ (Ne.symm hkb), hr, hs, hc0]
        simp [testProd]; ring
    rw [key, Multiset.card_cons, pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hrI hxβ) (Ideal.mul_mem_mul haI ih)
