-- Prove2me | solution 1 for GlobalTheory.ShFam.OddPrimesWithRootsOfUnity.nrm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:02:57.93642+00:00
-- url     : https://prove2.me/submissions/52ab9b73-07d0-4bb9-8d60-3ef365dff4a4

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Theorems.hex_01.hex_19.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_liesIn_genBd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
variable {σ σ' : c.F →+* ℂ}
variable [SmoothOfRelativeDimension Dw.dim (genStr Z)]
open GlobalTheory.ShFam.OddPrimesWithRootsOfUnity
variable (x : OddPrimesWithRootsOfUnity Z)
namespace GlobalTheory.ShFam.OddPrimesWithRootsOfUnity
theorem _root_.solution {y : CxPts (genStr Z) σ} (h : ¬ LiesIn y (genBd Z)) (i : Fin x.m) : 0 < x.nrm σ i y :=
  ((x.nrm_div σ i).pos_iff y).2 fun h' => h ((x.liesIn_genBd_iff y).2 ⟨i, h'⟩)
end GlobalTheory.ShFam.OddPrimesWithRootsOfUnity
