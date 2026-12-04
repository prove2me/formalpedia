-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.secondCountableTopology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:33.809699+00:00
-- url     : https://prove2.me/submissions/a4f6b8bc-d9e9-4447-a347-2b1b04255a06

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_9c.hex_0e.Thm_GlobalTheory_Points_Pts_secondCountableTopology_of_cover
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
  {X S : Scheme.{0}}
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution [T1Space C] [SecondCountableTopology C] (p : X ⟶ S)
    [LocallyOfFiniteType p] [QuasiCompact p] (s : Sp C ⟶ S) : SecondCountableTopology (PtsOver p s) := by
  have : CompactSpace (pullback p s : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd p s)
  let 𝒰 := (pullback p s).affineCover.finiteSubcover
  have := Pts.secondCountableTopology_of_cover (pullback.snd p s)
    (U := fun i => (𝒰.f i).opensRange) (fun i => isAffineOpen_opensRange _) 𝒰.iSup_opensRange
  exact (PtsOver.baseChangeHomeomorph (IsPullback.of_hasPullback p s)).symm.secondCountableTopology
end PtsOver
end GlobalTheory.Points
