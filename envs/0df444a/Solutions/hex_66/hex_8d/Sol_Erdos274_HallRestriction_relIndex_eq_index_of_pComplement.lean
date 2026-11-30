-- Prove2me | solution 1 for Erdos274.HallRestriction.relIndex_eq_index_of_pComplement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:38.830811+00:00
-- url     : https://prove2.me/submissions/ff69a5cd-2315-4749-81e7-e5752a9ed379

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_f3.hex_1c.Thm_Erdos274_HallRestriction_relIndex_eq_index_of_hall

set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
namespace Erdos274.HallRestriction
theorem _root_.solution [Finite G] {p n : ℕ} (hp : p.Prime)
    {K X : Subgroup G} (hK : ¬ p ∣ Nat.card K) (hKi : K.index = p ^ n)
    (hX : ¬ p ∣ X.index) : X.relIndex K = X.index := by
  have hcop : Nat.Coprime (Nat.card K) K.index := by
    rw [hKi]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hK).symm
  refine relIndex_eq_index_of_hall hcop ?_
  have hgx : X.index * Nat.card X = Nat.card G := Subgroup.index_mul_card X
  have hgk : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
  have hdvd : K.index ∣ X.index * Nat.card X := by
    rw [hgx, ← hgk]
    exact Dvd.intro _ rfl
  rw [hKi] at hdvd ⊢
  refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ hdvd)
  exact Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hX)
end Erdos274.HallRestriction
