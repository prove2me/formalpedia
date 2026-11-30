-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.proG_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:27.389697+00:00
-- url     : https://prove2.me/submissions/dde774d0-476f-40da-b59e-fc58fc2e16c4

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
variable {F E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (g : ℕ) (hg : g.Prime) (Uw : Subgroup G) (h : IsProG g Uw)
    (x : G) (hx : x ∈ Uw) (hfin : IsOfFinOrder x) : ∃ m : ℕ, orderOf x = g ^ m := by
  classical
  obtain ⟨hc, hidx⟩ := h
  haveI : CompactSpace Uw := isCompact_iff_compactSpace.mp hc
  haveI : T1Space Uw := inferInstance
  let xu : Uw := ⟨x, hx⟩
  have hxu : orderOf xu = orderOf x := by
    exact Subgroup.orderOf_mk x hx
  have hnpos : 0 < orderOf x := hfin.orderOf_pos
  let Z : Finset Uw := (Finset.Ioo 0 (orderOf x)).image (fun j => xu ^ j)
  have hZ : IsOpen ((↑Z : Set Uw)ᶜ) := (Z.finite_toSet.isClosed).isOpen_compl
  have h1 : (1 : Uw) ∈ (↑Z : Set Uw)ᶜ := by
    intro hm
    obtain ⟨j, hj, hj1⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hm)
    obtain ⟨hj0, hjn⟩ := Finset.mem_Ioo.1 hj
    have := orderOf_le_of_pow_eq_one hj0 hj1
    omega
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup Uw, (N : Set Uw) ⊆ (↑Z : Set Uw)ᶜ := by
    haveI : T2Space Uw := inferInstance
    obtain ⟨H, hH⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := ProfiniteGrp.of Uw) hZ h1
    exact ⟨H, hH⟩
  haveI hNn : N.toSubgroup.Normal := N.isNormal'
  obtain ⟨m, hm⟩ := hidx N.toSubgroup N.isOpen' hNn
  have hpow : xu ^ (g ^ m) ∈ N.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hm]
    exact pow_card_eq_one'
  have hdvd : orderOf x ∣ g ^ m := by
    by_contra hnd
    have hj0 : 0 < g ^ m % orderOf x :=
      Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hjn : g ^ m % orderOf x < orderOf x := Nat.mod_lt _ hnpos
    have hmem : xu ^ (g ^ m % orderOf x) ∈ N.toSubgroup := by
      rw [← hxu, pow_mod_orderOf]
      exact hpow
    have hZm : xu ^ (g ^ m % orderOf x) ∈ (↑Z : Set Uw) :=
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_Ioo.2 ⟨hj0, hjn⟩, rfl⟩)
    exact hN hmem hZm
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hg).1 hdvd
  exact ⟨i, hi⟩
end Formalism.MainNotions.UnusedSlot33
