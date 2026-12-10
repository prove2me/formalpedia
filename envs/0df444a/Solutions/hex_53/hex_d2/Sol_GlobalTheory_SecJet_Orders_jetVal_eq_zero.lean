-- Prove2me | solution 1 for GlobalTheory.SecJet.Orders.jetVal_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:19:01.639354+00:00
-- url     : https://prove2.me/submissions/431981fc-aab1-476f-abdb-2d57f1938106

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_61.hex_93.Thm_GlobalTheory_SecJet_Orders_topCoeff_eq_zero
import Theorems.hex_b0.hex_c8.Thm_GlobalTheory_SecJet_Orders_valR_eq
import Theorems.hex_ed.hex_3a.Thm_GlobalTheory_SecJet_Orders_fst_vh_tangent
import Theorems.hex_66.hex_65.Thm_GlobalTheory_SecJet_Orders_lineMap_vh
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_63.hex_51.Thm_GlobalTheory_HolLieFrame_isTangent_one
import Theorems.hex_da.hex_b6.Thm_GlobalTheory_KS_SquareField_isTangent_one
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_KS_VertFib_top_le_epsPt
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.SecJet.Orders
theorem _root_.solution {y : epsR R ⟶ G} (hy : IsTangent y) {U : G.left.Opens} (he : ⊤ ≤ orig G ⁻¹ᵁ U) {k i : ℕ}
    (h : k < i) (u z : Γ(G.left, U)) (hz : vh (orig G) U he z = 0) : jetVal y k U (u * z ^ i) = 0 := by
  rw [jetVal]
  erw [valR_eq _ _ (top_le_epsPt hy he k)]
  rw [map_mul, map_pow]
  refine topCoeff_eq_zero h _ _ ?_
  erw [lineMap_vh hy isTangent_one he 0 (linePt_zero hy), fst_vh_tangent isTangent_one he, hz]
end GlobalTheory.SecJet.Orders
