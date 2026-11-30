-- Prove2me | solution 1 for ReciprocityTheory.Coh.InflationIsomorphism.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:21.107985+00:00
-- url     : https://prove2.me/submissions/55f28775-c7fa-4ee7-9060-de8237cc2c44

import Definitions.hex_9a.hex_52.Def_ReciprocityTheory_GroupCohomology_CardLenStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_00.hex_06.Def_ReciprocityTheory_GroupCohomology_PairHomFCoeOfId
import Definitions.hex_c8.hex_76.Def_ReciprocityTheory_GroupCohomology_ResNormalHolds
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_fa.hex_a0.Def_ReciprocityTheory_GroupCohomology_Shapiro
import Definitions.hex_b9.hex_82.Def_ReciprocityTheory_GroupCohomology_Section
import Definitions.hex_a1.hex_d8.Def_ReciprocityTheory_GroupCohomology_InfIsoB
import Definitions.hex_50.hex_d2.Def_ReciprocityTheory_GroupCohomology_InfIso
import Theorems.hex_50.hex_a6.Thm_ReciprocityTheory_Coh_InflationIsomorphism_H_comm
import Theorems.hex_7d.hex_e8.Thm_ReciprocityTheory_Coh_InflationIsomorphism_admissible_character_inv
import Theorems.hex_b4.hex_df.Thm_ReciprocityTheory_Coh_InflationIsomorphism_CG_acyc
import Theorems.hex_92.hex_80.Thm_ReciprocityTheory_Coh_InflationIsomorphism_QC_acyc
import Theorems.hex_a9.hex_b1.Thm_ReciprocityTheory_Coh_InflationIsomorphism_admissible_compact_discrete
import Theorems.hex_2d.hex_3e.Thm_ReciprocityTheory_Coh_InflationIsomorphism_deg0
import Theorems.hex_e5.hex_68.Thm_ReciprocityTheory_Coh_InflationIsomorphism_invPair_comm
import Theorems.hex_18.hex_dc.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_invariants_isInvRep
import Theorems.hex_6a.hex_12.Thm_ReciprocityTheory_Coh_admissibility_holds
import Theorems.hex_c5.hex_e6.Thm_ReciprocityTheory_Coh_connNat_holds
import Theorems.hex_61.hex_13.Thm_ReciprocityTheory_Coh_lES_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx Function Topology
noncomputable section
universe u
open ReciprocityTheory.Coh.InflationIsomorphism
variable {R : Type u} [CommRing R]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]
namespace ReciprocityTheory.Coh.InflationIsomorphism
theorem _root_.solution (hN : IsClosed (N : Set G)) (hW : ∀ W : Subgroup N, IsOpen (W : Set N) → IsUnit (W.index : R))
    (n : ℕ) : ∀ (M : TRep R G) [DiscreteTopology M.V] (Q : TRep R (G ⧸ N)) (P : Pair Q M),
    IsInvRep M N Q P → Bijective (P.hom.H n) := by
  induction n with
  | zero => exact fun M _ Q P hP => deg0 M Q P hP
  | succ n ih =>
  intro M _ Q P hP
  have hC := InflationRestrictionInvariants.invariants_isInvRep (CG M) N
  have hQ := InflationRestrictionInvariants.invariants_isInvRep (QG M) N
  have hadm := admissible_character_inv hN hW M hP hC hQ
  have hs := admissibility_holds R (G ⧸ N) _ _ _ _ _ hadm
  have hs' := admissibility_holds R G _ _ _ _ _ (admissible_compact_discrete M)
  obtain ⟨⟨δ, hδ, hL⟩, -⟩ := lES_holds R _ _ _ _ _ hs
  obtain ⟨⟨δ', hδ', hL'⟩, -⟩ := lES_holds R _ _ _ _ _ hs'
  have c1 := invPair_comm hP hC (iCG M) (iCG_equiv M) continuous_of_discreteTopology
  have c2 := invPair_comm hC hQ (pLin M) (pLin_equiv M)
    (pLin_cont M)
  have hnat := connNat_holds R _ _ _ _ _ _ _ _ _ _ P.hom _ _ δ δ' hs hs' c1 c2 hδ hδ'
  have hβ := ih (CG M) _ _ hC
  have hγ := ih (QG M) _ _ hQ
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := ((hL.exA n) y).1 (QC_acyc M hC n _)
    rw [← hnat] at hy
    obtain ⟨c, hc⟩ := ((hL'.exC n) _).1 hy
    obtain ⟨c', rfl⟩ := hβ.2 c
    rw [← H_comm _ (pP M).hom _ _ c2 n c'] at hc
    rw [← hγ.1 hc]
    exact ((hL.exC n) _).2 ⟨c', rfl⟩
  · intro y
    obtain ⟨x, rfl⟩ := ((hL'.exA n) y).1 (CG_acyc M n _)
    obtain ⟨x', rfl⟩ := hγ.2 x
    exact ⟨δ n x', (hnat n x').symm⟩
end ReciprocityTheory.Coh.InflationIsomorphism
