-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.t2Space_fractionRing_of_padicCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:37:03.381914+00:00
-- url     : https://prove2.me/submissions/e3ccd031-0d1a-4f21-8cd2-23564eb3c2c6

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (ℓ : ℕ) (hO : PadicCoeff ℓ O) (hF : FracTop O) : T2Space (FractionRing O) := by
  haveI := hO.t2
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun z hz => ?_
  by_cases h : z ∈ Set.range (algebraMap O (FractionRing O))
  · obtain ⟨w, rfl⟩ := h
    have hw : w ≠ 0 := by
      rintro rfl
      exact hz (map_zero _)
    obtain ⟨U1, U2, hU1, _, h0, hw', hd⟩ := t2_separation hw.symm
    refine ⟨algebraMap O _ '' U1, (hF.emb.isOpenMap U1 hU1).mem_nhds ⟨0, h0, map_zero _⟩, ?_⟩
    rintro ⟨v, hv, hvw⟩
    have hvw' : v = w := IsFractionRing.injective O (FractionRing O) hvw
    subst hvw'
    exact Set.disjoint_left.1 hd hv hw'
  · exact ⟨_, hF.emb.isOpen_range.mem_nhds ⟨0, map_zero _⟩, h⟩
end Formalism.MainNotions.N.KLat
