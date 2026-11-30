-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:26.932728+00:00
-- url     : https://prove2.me/submissions/7d938c8b-8a19-47f1-bb5d-fc58333c6cb2

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (A : Type) [CommRing A] [Finite A] (m : Ideal A) :
    ∃ e : A, IsIdempotentElem e ∧ 1 - e ∈ m ∧ ∀ t ∈ m, IsNilpotent (e * t) := by
  classical
  haveI := Fintype.ofFinite A
  have hpow : ∀ t : A, ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (t ^ n) := fun t => by
    obtain ⟨i, j, hij, h⟩ : ∃ i j : ℕ, i < j ∧ t ^ i = t ^ j := by
      obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => t ^ n)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨i, j, hl, h⟩
      · exact ⟨j, i, hl, h.symm⟩

    set d := j - i with hd
    have hd0 : 0 < d := by omega
    have hper : ∀ n a : ℕ, i ≤ a → t ^ (a + n * d) = t ^ a := by
      intro n a ha
      have h1 : ∀ a : ℕ, i ≤ a → t ^ (a + d) = t ^ a := by
        intro a ha
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
        have : i + b + d = j + b := by omega
        rw [this, pow_add, pow_add, h]
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show a + (n + 1) * d = (a + n * d) + d by ring, h1 _ (by omega), ih]
    refine ⟨(i + 1) * d, by positivity, ?_⟩
    unfold IsIdempotentElem
    rw [← pow_add]
    exact hper _ _ (by nlinarith)
  choose N hN0 hN using hpow
  let S : Finset A := Finset.univ.filter (· ∈ m)
  refine ⟨∏ t ∈ S, (1 - t ^ N t), ?_, ?_, ?_⟩
  · exact Finset.prod_induction _ IsIdempotentElem (fun a b ha hb => ha.mul hb)
      IsIdempotentElem.one fun t _ => (hN t).one_sub
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_prod, sub_eq_zero]
    refine (Finset.prod_eq_one fun t ht => ?_).symm
    have htm : t ∈ m := (Finset.mem_filter.1 ht).2
    have : t ^ N t ∈ m := Ideal.pow_mem_of_mem m htm _ (hN0 t)
    rw [map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.2 this, sub_zero]
  · intro t ht
    have hS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
    refine ⟨N t, ?_⟩
    rw [mul_pow, ← Finset.mul_prod_erase S _ hS, mul_pow, mul_comm, ← mul_assoc]
    have h0 : t ^ N t * (1 - t ^ N t) = 0 := by
      rw [mul_sub, mul_one, (hN t).eq, sub_self]
    have h1 : t ^ N t * (1 - t ^ N t) ^ N t = 0 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hN0 t).ne'
      rw [hn, pow_succ' (1 - t ^ _), ← hn, ← mul_assoc, h0, zero_mul]
    rw [h1, zero_mul]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
