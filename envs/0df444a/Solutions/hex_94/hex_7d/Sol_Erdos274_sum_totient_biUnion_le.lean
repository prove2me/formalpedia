-- Prove2me | solution 1 for Erdos274.sum_totient_biUnion_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:06.335883+00:00
-- url     : https://prove2.me/submissions/bb729d6c-69f0-4f33-85b4-32da6ec7b5e2

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
variable {κ : Type*} [Fintype κ]
namespace Erdos274
theorem _root_.solution {p : ℕ} (hp : p.Prime) (m a : κ → ℕ)
    (hm : ∀ j, ¬ p ∣ m j) (hm0 : ∀ j, 0 < m j) :
    ∑ d ∈ univ.biUnion fun j ↦ (m j * p ^ a j).divisors, d.totient ≤
      ∑ d' ∈ univ.biUnion fun j ↦ (m j).divisors,
        d'.totient * p ^ ((univ.filter fun j ↦ d' ∣ m j).sup a) := by
  classical
  set D : Finset ℕ := univ.biUnion fun j ↦ (m j * p ^ a j).divisors with hD
  set D' : Finset ℕ := univ.biUnion fun j ↦ (m j).divisors with hD'
  set ψ : ℕ → ℕ := fun d ↦ ordCompl[p] d with hψ
  -- Membership unpacking: any `d ∈ D` has `p`-free part dividing some `m j`
  -- and `p`-exponent at most the corresponding `a j`.
  have hkey : ∀ d ∈ D, ∃ j, ψ d ∣ m j ∧ d.factorization p ≤ a j := by
    intro d hd
    obtain ⟨j, -, hdj⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp hdj
    refine ⟨j, ?_, ?_⟩
    · have h1 := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
      rwa [Nat.ordCompl_mul, Nat.ordCompl_self_pow hp,
        show ordCompl[p] (m j) = m j by
          simp [Nat.factorization_eq_zero_of_not_dvd (hm j)], mul_one] at h1
    · have h2 := (Nat.factorization_le_iff_dvd
        (Nat.pos_of_mem_divisors hdj).ne' hne).mpr hdvd
      have h3 := Finsupp.le_def.mp h2 p
      rwa [Nat.factorization_mul (hm0 j).ne' (pow_ne_zero _ hp.pos.ne'),
        hp.factorization_pow, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (hm j), Finsupp.single_eq_same,
        zero_add] at h3
  have hmaps : ∀ d ∈ D, ψ d ∈ D' := fun d hd ↦ by
    obtain ⟨j, hj, -⟩ := hkey d hd
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Nat.mem_divisors.mpr ⟨hj, (hm0 j).ne'⟩⟩
  -- Fiber the sum over the `p`-free part.
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d ↦ d.totient)]
  refine Finset.sum_le_sum fun d' hd' ↦ ?_
  set A := (univ.filter fun j ↦ d' ∣ m j).sup a with hA
  have hd'p : ¬ p ∣ d' := by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hd'
    exact fun hdvd ↦ hm j (hdvd.trans (Nat.mem_divisors.mp hj).1)
  -- Reindex the fiber by the `p`-exponent.
  have hfib : ∀ d ∈ D.filter fun d ↦ ψ d = d', d' * p ^ d.factorization p = d := by
    intro d hd
    obtain ⟨-, hdψ⟩ := Finset.mem_filter.mp hd
    rw [← hdψ, hψ, mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self d p
  have hinj : ∀ x ∈ D.filter fun d ↦ ψ d = d', ∀ y ∈ D.filter fun d ↦ ψ d = d',
      x.factorization p = y.factorization p → x = y := fun x hx y hy hxy ↦ by
    rw [← hfib x hx, ← hfib y hy, hxy]
  calc ∑ d ∈ D.filter (fun d ↦ ψ d = d'), d.totient
      = ∑ c ∈ (D.filter fun d ↦ ψ d = d').image fun d ↦ d.factorization p,
          (d' * p ^ c).totient := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [hfib d hd]
    _ ≤ ∑ c ∈ Finset.range (A + 1), (d' * p ^ c).totient := by
        refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hdD, -⟩ := Finset.mem_filter.mp hd
        obtain ⟨j, hj1, hj2⟩ := hkey d hdD
        have : d.factorization p ≤ A := by
          refine le_trans hj2 (Finset.le_sup ?_)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (Finset.mem_filter.mp hd).2 ▸ hj1⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
    _ = d'.totient * ∑ c ∈ Finset.range (A + 1), (p ^ c).totient := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        exact Nat.totient_mul
          (Nat.Coprime.pow_right c ((hp.coprime_iff_not_dvd.mpr hd'p).symm))
    _ = d'.totient * p ^ A := by
        congr 1
        have := Nat.sum_totient (p ^ A)
        rwa [Nat.divisors_prime_pow hp, Finset.sum_map] at this
end Erdos274
