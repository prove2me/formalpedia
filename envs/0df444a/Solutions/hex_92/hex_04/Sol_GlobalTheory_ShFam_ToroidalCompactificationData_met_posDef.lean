-- Prove2me | solution 1 for GlobalTheory.ShFam.ToroidalCompactificationData.met_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:29:51.245354+00:00
-- url     : https://prove2.me/submissions/ba7401c4-8305-4676-b82b-b7af5f1b6c51

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Theorems.hex_31.hex_6f.Thm_GlobalTheory_ShFam_isUnit_coOm
import Theorems.hex_81.hex_09.Thm_GlobalTheory_ShFam_isUnit_coW
import Theorems.hex_82.hex_83.Thm_GlobalTheory_ShFam_FinalTheorems_p0_eq
import Theorems.hex_4c.hex_03.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_gramW_posDef
import Theorems.hex_38.hex_a2.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_gramOm_posDef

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
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
variable {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) (L : CmList A)
namespace GlobalTheory.ShFam
namespace ToroidalCompactificationData
theorem _root_.solution (k : s.Comp) (z : Pt D.what₂.Tau j (N - j)) (t : D.what₂.Tau) :
    (x.metW L k z t).PosDef ∧ (x.metOm L k z t).PosDef :=
  ⟨(x.gramW_posDef L k _ t).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.2
    ((isUnit_iff_isUnit_det _).2 (isUnit_coW _ _ (s.p0_eq k) (s.frameOver L k z).2 _)))),
   (x.gramOm_posDef L k _ t).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.2
    ((isUnit_iff_isUnit_det _).2 (isUnit_coOm _ _ (s.p0_eq k) (s.frameOver L k z).2 _))))⟩
end ToroidalCompactificationData
end GlobalTheory.ShFam
