-- Prove2me | solution 1 for GreedyUniformity.fibre_mixedSpiderNoncenter_eq_sdiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:59.606512+00:00
-- url     : https://prove2.me/submissions/38e82b26-c9c7-41b3-9cb5-cd295d449b92

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_07.hex_44.Thm_GreedyUniformity_mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff
public import Theorems.hex_0f.hex_c7.Thm_GreedyUniformity_greedyOutput_mixedSpiderNoncenter_iff
public import Theorems.hex_d9.hex_4c.Thm_GreedyUniformity_mem_mixedSpiderExceptionalOrders_iff
public import Theorems.hex_b9.hex_81.Thm_GreedyUniformity_mem_mixedSpiderOrientationOrders_iff


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k)) :
    fibre (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) =
      mixedSpiderOrientationOrders (l := l) S \
        mixedSpiderExceptionalOrders (l := l) S := by
  classical
  ext order
  constructor
  · intro hfib
    rcases (fibre_mem_iff _ _ _).1 hfib with ⟨horder, hout⟩
    have hcert :
        MixedSpiderNoncenterOrderCertificate S order :=
      (greedyOutput_mixedSpiderNoncenter_iff hl S horder).1 hout
    rcases
      (mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first S).1 hcert with
      ⟨_, hpat, hnotfirst⟩
    apply Finset.mem_sdiff.2
    refine ⟨(mem_mixedSpiderOrientationOrders_iff).2 ⟨horder, hpat⟩, ?_⟩
    intro hexc
    have hfirst :=
      ((mem_mixedSpiderExceptionalOrders_iff).1 hexc).2.1
    exact hnotfirst hfirst
  · intro hsdiff
    rcases Finset.mem_sdiff.1 hsdiff with ⟨horient, hnexc⟩
    rcases (mem_mixedSpiderOrientationOrders_iff).1 horient with
      ⟨horder, hpat⟩
    have hnotfirst :
        firstInFinset (mixedSpiderRelevant (l := l) S)
          (mixedSpiderRelevant_nonempty S) order ≠ center := by
      intro hfirst
      apply hnexc
      exact (mem_mixedSpiderExceptionalOrders_iff).2
        ⟨horder, hfirst, hpat⟩
    have hcert :
        MixedSpiderNoncenterOrderCertificate S order :=
      (mixedSpiderNoncenterOrderCertificate_iff_pattern_not_first S).2
        ⟨horder, hpat, hnotfirst⟩
    apply (fibre_mem_iff _ _ _).2
    refine ⟨horder, ?_⟩
    exact (greedyOutput_mixedSpiderNoncenter_iff hl S horder).2 hcert
end GreedyUniformity
