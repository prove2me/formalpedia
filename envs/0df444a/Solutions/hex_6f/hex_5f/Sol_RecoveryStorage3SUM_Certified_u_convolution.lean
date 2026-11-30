-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.u_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:23.496683+00:00
-- url     : https://prove2.me/submissions/35d0b897-d0a1-4d5e-ad6e-fbf5d16e6ac4

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

namespace RS3_UConv

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified

theorem res_cast (p : ℕ) (hp : 0 < p) (x : ℤ) : (residue p x : ℤ) = x % p := by
  unfold residue
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))

theorem res_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  have h1 := res_cast p hp x
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < (p : ℤ) by exact_mod_cast hp)
  omega

/-- The residue of a sum is the reduced sum of the residues. -/
theorem res_add (p : ℕ) (hp : 0 < p) (a b : ℤ) :
    residue p (a + b) = (residue p a + residue p b) % p := by
  have ha := res_cast p hp a
  have hb := res_cast p hp b
  have h : (residue p (a + b) : ℤ) = (((residue p a + residue p b) % p : ℕ) : ℤ) := by
    rw [res_cast p hp, Int.add_emod, ← ha, ← hb]
    push_cast
    rfl
  exact_mod_cast h

theorem mod_small (x p : ℕ) (hp : 0 < p) (hx : x < 2 * p) :
    (x < p ∧ x % p = x) ∨ (p ≤ x ∧ x % p = x - p) := by
  by_cases h : x < p
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `a + b ≡ r` iff `b ≡ r - a (mod p)`, in residue form. -/
theorem arith (p r : ℕ) (hp : 0 < p) (hr : r < p) (a b : ℤ) :
    residue p (a + b) = r ↔ residue p b = (r + p - residue p a) % p := by
  rw [res_add p hp]
  have ha := res_lt p hp a
  have hb := res_lt p hp b
  rcases mod_small (residue p a + residue p b) p hp (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases mod_small (r + p - residue p a) p hp (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  · rw [h2, h4]; omega

theorem sum_class (A B : Finset ℤ) (p r : ℕ) (hp : 0 < p) (hr : r < p) (f : ℤ → ℤ → ℤ) :
    ∑ x ∈ resClass A B p r, f x.1 x.2 = ∑ u ∈ Finset.range p,
      ∑ a ∈ A.filter (fun a => residue p a = u),
        ∑ b ∈ B.filter (fun b => residue p b = (r + p - u) % p), f a b := by
  have hR : ∑ u ∈ Finset.range p, ∑ a ∈ A.filter (fun a => residue p a = u),
        ∑ b ∈ B.filter (fun b => residue p b = (r + p - u) % p), f a b =
      ∑ u ∈ Finset.range p, ∑ a ∈ A.filter (fun a => residue p a = u),
        ∑ b ∈ B.filter (fun b => residue p b = (r + p - residue p a) % p), f a b := by
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun a ha => ?_))
    rw [(Finset.mem_filter.mp ha).2]
  rw [hR, Finset.sum_fiberwise_of_maps_to (g := fun a => residue p a)
    (fun a _ => Finset.mem_range.mpr (res_lt p hp a))]
  unfold resClass
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.filter_congr (fun b _ => arith p r hp hr a b)) (fun _ _ => rfl)

end RS3_UConv

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified in
theorem solution (A B : Finset ℤ) (p r : ℕ) (hp : 0 < p) (hr : r < p) :
    U A B p 0 r = ∑ u ∈ Finset.range p, pw A p 0 u * pw B p 0 ((r + p - u) % p) ∧
      U A B p 1 r = ∑ u ∈ Finset.range p,
        (pw A p 1 u * pw B p 0 ((r + p - u) % p) + pw A p 0 u * pw B p 1 ((r + p - u) % p)) ∧
      U A B p 2 r = ∑ u ∈ Finset.range p,
        (pw A p 2 u * pw B p 0 ((r + p - u) % p) + 2 * (pw A p 1 u * pw B p 1 ((r + p - u) % p)) +
          pw A p 0 u * pw B p 2 ((r + p - u) % p)) := by
  unfold U
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [RS3_UConv.sum_class A B p r hp hr (fun a b => (a + b) ^ _)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    unfold pw
    simp only [Finset.sum_mul_sum]
    try simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
