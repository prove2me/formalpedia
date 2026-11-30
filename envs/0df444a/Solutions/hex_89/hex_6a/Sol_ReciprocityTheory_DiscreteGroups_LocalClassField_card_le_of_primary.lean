-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.card_le_of_primary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:33:57.353435+00:00
-- url     : https://prove2.me/submissions/e36daa72-504f-4708-ba64-d1a69a9c97a0

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_c5.hex_fc.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CyclicBr
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_51.hex_0a.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_BrBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {A : Type*} [AddCommGroup A] (n : ℕ) (hn : 0 < n) (hA : ∀ a : A, n • a = 0)
    (h : ∀ l : ℕ, l.Prime → Finite {a : A // ∃ k : ℕ, l ^ k • a = 0} ∧
      Nat.card {a : A // ∃ k : ℕ, l ^ k • a = 0} ≤ l ^ n.factorization l) :
    Finite A ∧ Nat.card A ≤ n := by
  classical
  let T : n.primeFactors → Type _ := fun l => {a : A // ∃ k : ℕ, l.1 ^ k • a = 0}
  have hfin : ∀ l, Finite (T l) := fun l => (h l.1 (Nat.prime_of_mem_primeFactors l.2)).1
  let F : A → ∀ l, T l := fun a l => ⟨(n / l.1 ^ n.factorization l.1) • a, n.factorization l.1, by
    rw [smul_smul, Nat.mul_div_cancel' (Nat.ordProj_dvd n l.1)]; exact hA a⟩
  have hF0 : ∀ a : A, (∀ l : n.primeFactors, (n / l.1 ^ n.factorization l.1) • a = 0) → a = 0 := fun a ha => by
    rw [← AddMonoid.addOrderOf_eq_one_iff]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqn : q ∣ n := hqd.trans (addOrderOf_dvd_of_nsmul_eq_zero (hA a))
    have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqn, hn.ne'⟩
    exact Nat.not_dvd_ordCompl hq hn.ne' (hqd.trans (addOrderOf_dvd_of_nsmul_eq_zero (ha ⟨q, hmem⟩)))
  have hinj : Injective F := fun a b hab => by
    rw [← sub_eq_zero]
    refine hF0 _ fun l => ?_
    rw [smul_sub, sub_eq_zero]
    exact congrArg Subtype.val (congrFun hab l)
  refine ⟨Finite.of_injective F hinj, (Nat.card_le_card_of_injective F hinj).trans ?_⟩
  rw [Nat.card_pi]
  calc ∏ l : n.primeFactors, Nat.card (T l) ≤ ∏ l : n.primeFactors, l.1 ^ n.factorization l.1 :=
        Finset.prod_le_prod' fun l _ => (h l.1 (Nat.prime_of_mem_primeFactors l.2)).2
    _ = n := by
        rw [Finset.prod_coe_sort n.primeFactors (fun l => l ^ n.factorization l)]
        exact Nat.prod_factorization_pow_eq_self hn.ne'
end ReciprocityTheory.DiscreteGroups.LocalClassField
