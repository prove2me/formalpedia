-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.exists_cyclic_quotient_nl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:18:36.442042+00:00
-- url     : https://prove2.me/submissions/f07f46f6-695c-44d0-a1a3-b53d6356c6e8

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit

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
open scoped commutatorElement
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (H : Subgroup G) (s : G), H.Normal ∧ H ≠ ⊤ ∧ ∀ g : G, ∃ k : ℤ, (s ^ k)⁻¹ * g ∈ H := by
  obtain ⟨H, hH, hle⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hn : H.Normal := ⟨fun n hn g => by
    have h1 : ⁅g, n⁆ ∈ H := hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have h2 := H.mul_mem h1 hn
    rwa [commutatorElement_def, inv_mul_cancel_right] at h2⟩
  obtain ⟨s, hs⟩ : ∃ s, s ∉ H := by
    by_contra hc
    push Not at hc
    exact hH.1 (eq_top_iff.2 fun x _ => hc x)
  refine ⟨H, s, hn, hH.1, ?_⟩
  let V : Subgroup G := (Subgroup.zpowers (QuotientGroup.mk s : G ⧸ H)).comap (QuotientGroup.mk' H)
  have hlt : H < V := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun h => hs (h ▸ (Subgroup.mem_zpowers _ : _ ∈ Subgroup.zpowers (QuotientGroup.mk s : G ⧸ H)))
    show (QuotientGroup.mk x : G ⧸ H) ∈ Subgroup.zpowers (QuotientGroup.mk s : G ⧸ H)
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _
  have hV : V = ⊤ := hH.2 V hlt
  intro g
  have hg : g ∈ V := hV ▸ Subgroup.mem_top g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (show (QuotientGroup.mk g : G ⧸ H) ∈ Subgroup.zpowers (QuotientGroup.mk s : G ⧸ H) from hg)
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.eq, QuotientGroup.mk_zpow, hk]
end ReciprocityTheory.DiscreteGroups.LocalClassField
