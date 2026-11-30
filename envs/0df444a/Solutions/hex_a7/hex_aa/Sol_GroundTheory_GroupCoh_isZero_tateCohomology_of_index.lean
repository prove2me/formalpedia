-- Prove2me | solution 1 for GroundTheory.GroupCoh.isZero_tateCohomology_of_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:15.559827+00:00
-- url     : https://prove2.me/submissions/85889254-6fe9-4189-9342-09f8f2ded8f1

import Mathlib
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Theorems.hex_e6.hex_32.Thm_GroundTheory_GroupCoh_index_smul_tateCohomology_eq_zero
import Theorems.hex_46.hex_bb.Thm_GroundTheory_GroupCoh_card_smul_tateCohomology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
namespace GroundTheory.GroupCoh
theorem _root_.solution (A : Rep.{u} k G) (n : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∃ P : Subgroup G, ¬ p ∣ P.index ∧
      ∀ [Fintype P], IsZero (tateCohomology (res P.subtype A) n)) :
    IsZero (tateCohomology A n) := by
  have hx : ∀ x : tateCohomology A n, x = 0 := by
    intro x
    by_contra hne
    have ho : addOrderOf x ∣ Fintype.card G :=
      addOrderOf_dvd_of_nsmul_eq_zero (card_smul_tateCohomology A n x)
    have ho1 : addOrderOf x ≠ 1 := fun h1 => hne (AddMonoid.addOrderOf_eq_one_iff.1 h1)
    obtain ⟨P, hidx, hP⟩ := h _ (Nat.minFac_prime ho1) ((Nat.minFac_dvd _).trans ho)
    let _ : Fintype P := Fintype.ofFinite P
    exact hidx ((Nat.minFac_dvd _).trans
      (addOrderOf_dvd_of_nsmul_eq_zero (index_smul_tateCohomology_eq_zero A n P hP x)))
  have : Subsingleton (tateCohomology A n) := ⟨fun a b => by rw [hx a, hx b]⟩
  exact ModuleCat.isZero_of_subsingleton _
end GroundTheory.GroupCoh
