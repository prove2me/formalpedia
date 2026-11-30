-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.row_tb_of_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:09:33.328286+00:00
-- url     : https://prove2.me/submissions/c1d410a6-76e5-4959-9f83-ad38d7d0fd97

import Definitions.hex_53.hex_2d.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapLift
import Definitions.hex_0c.hex_53.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealSecond
import Definitions.hex_af.hex_c9.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SourceCaseBSpecialHolds
import Definitions.hex_de.hex_9b.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_WFromFirstPredicates
import Definitions.hex_53.hex_45.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealLift
import Theorems.hex_e3.hex_57.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_tbWIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {A T' G : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group G]
    (ℓ : ℕ) [Fact ℓ.Prime] (M : Type) [AddCommGroup M] [Module A M] [Module O M]
    [SMulCommClass A O M] (r : G →* A) (χ : G →* T'ˣ) (E : A) (Dw : Subgroup G)
    (F : Submodule O (H1z (resRep (uRep O (M := M) r χ) Dw)))
    (u w : ℤ_[ℓ]ˣ) (s m e d : ℕ) (U : Finset ℤ) (h : RowTBW ℓ M r χ E Dw F u w s m e d U) :
    RowTB ℓ M r χ E Dw F u w s m e d U := by
  intro ψ hψ z hz
  obtain ⟨B, hB⟩ := h ψ hψ z hz
  exact ⟨B, tbWIn ℓ B.D u w s m e d U hB⟩
end Formalism.RepresentationBoundsCohomology.FIN
