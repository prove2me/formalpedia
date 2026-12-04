-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.IsPullbackBlowupSequence.nonempty_sequenceOfBlowupsPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:39:45.875274+00:00
-- url     : https://prove2.me/submissions/f835b1c2-bac9-48cb-8d8a-a91cebefddb5

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap
import Theorems.hex_b4.hex_1a.Thm_AlgebraicGeometry_Scheme_IdealSheafData_ne_top_of_mem_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
namespace IsPullbackBlowupSequence
theorem _root_.solution {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (h : IsPullbackBlowupSequence φ s' s) :
    Nonempty (SequenceOfBlowupsPullback φ s' s) := by
  obtain ⟨idx, e, hlt, hmono, hlen, hsup, hfst, hstep, hcen⟩ := h
  refine ⟨{
    idx := idx
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.projectionToBase (idx j))
    idx_length := hlen
    idx_lt := hlt
    idx_strictMono := fun j hj => hmono j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := ?_
    step := ?_
    center_comap := ?_
    center_ne_top := ?_
    omitted := ?_ }⟩
  · intro j hj
    have hp : IsPullback ((e j hj).hom ≫ pullback.snd φ (s.projectionToBase (idx j)))
        ((e j hj).hom ≫ pullback.fst φ (s.projectionToBase (idx j))) (s.projectionToBase (idx j)) φ :=
      SequenceOfBlowupsPullback.isPullback_iso_hom_comp (e j hj)
        (IsPullback.of_hasPullback φ (s.projectionToBase (idx j))).flip
    rw [hfst j hj] at hp
    exact hp
  · intro j hj
    have hr : idx j ≤ idx (j + 1) := le_of_lt (hmono j (j + 1) hj (Nat.lt_succ_self j))
    have hs2 : (s'.transitionMapSucc j ≫ (e j (le_of_lt hj)).hom) ≫
          pullback.snd φ (s.projectionToBase (idx j)) =
        ((e (j + 1) hj).hom ≫ s.pullbackTransitionMap φ hr) ≫ pullback.snd φ (s.projectionToBase (idx j)) :=
      congrArg (fun m => m ≫ pullback.snd φ (s.projectionToBase (idx j))) (hstep j hj hr)
    calc s'.transitionMapSucc j ≫ ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.projectionToBase (idx j)))
        = (s'.transitionMapSucc j ≫ (e j (le_of_lt hj)).hom) ≫
            pullback.snd φ (s.projectionToBase (idx j)) := (Category.assoc _ _ _).symm
      _ = ((e (j + 1) hj).hom ≫ s.pullbackTransitionMap φ hr) ≫
            pullback.snd φ (s.projectionToBase (idx j)) := hs2
      _ = (e (j + 1) hj).hom ≫
            (s.pullbackTransitionMap φ hr ≫ pullback.snd φ (s.projectionToBase (idx j))) := Category.assoc _ _ _
      _ = (e (j + 1) hj).hom ≫
            (pullback.snd φ (s.projectionToBase (idx (j + 1))) ≫ s.transitionMap hr) := by
              rw [SequenceOfBlowups.pullbackTransitionMap_comp_snd]
      _ = ((e (j + 1) hj).hom ≫ pullback.snd φ (s.projectionToBase (idx (j + 1)))) ≫
            s.transitionMap hr := (Category.assoc _ _ _).symm
  · exact hcen
  · intro j hj htop
    obtain ⟨x, hx⟩ := (hsup (idx j) (hlt j hj)).mpr ⟨j, hj, rfl⟩
    refine AlgebraicGeometry.Scheme.IdealSheafData.ne_top_of_mem_support _ x hx ?_
    have h1 : (s.center (idx j)).comap
        ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.projectionToBase (idx j))) = ⊤ :=
      (hcen j hj).symm.trans htop
    have h2 : ((s.center (idx j)).comap
          ((e j (le_of_lt hj)).hom ≫ pullback.snd φ (s.projectionToBase (idx j)))).comap
          (e j (le_of_lt hj)).inv =
        (⊤ : (s'.schemeAt j).IdealSheafData).comap (e j (le_of_lt hj)).inv := by
      rw [h1]
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id_assoc,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · intro i hi hmiss z hz x' heq
    obtain ⟨w, _, hw2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x' z heq
    have hmem : w ∈ ((s.center i).comap (pullback.snd φ (s.projectionToBase i))).support := by
      have hw : (pullback.snd φ (s.projectionToBase i)).base w ∈ (s.center i).support := by
        rw [hw2]
        exact hz
      exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap.mpr hw
    obtain ⟨j, hj, hji⟩ := (hsup i hi).mp ⟨w, hmem⟩
    exact hmiss j hj hji
end IsPullbackBlowupSequence
end FunctorialResolution.EmbeddedResolution
