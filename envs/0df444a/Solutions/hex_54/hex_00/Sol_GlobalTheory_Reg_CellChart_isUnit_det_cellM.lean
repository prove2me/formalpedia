-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.isUnit_det_cellM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:53.964117+00:00
-- url     : https://prove2.me/submissions/a9beb497-f1cb-44c8-a621-f6c5ca342594

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_e3.hex_ab.Thm_GlobalTheory_Reg_CellChart_lowM_zero
import Theorems.hex_32.hex_f3.Thm_GlobalTheory_Reg_CellChart_lowM_diag
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_Reg_CellChange_lowM_diag
import Theorems.hex_98.hex_cc.Thm_GlobalTheory_det_eq_one_of_lower_unitriangular
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
variable {T S : Type} [CommRing S] {r : T → ℕ}
variable (σ : ∀ τ, Equiv.Perm (Fin (r τ))) (x : (Σ τ : T, {p : Fin (r τ) × Fin (r τ) // p.1 < p.2}) → S)
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (τ : T) : IsUnit (cellM σ x τ).det := by
  rw [cellM, Matrix.det_permute, det_eq_one_of_lower_unitriangular _ (lowM_zero x τ) (lowM_diag x τ), _root_.mul_one]
  exact ((Equiv.Perm.sign (σ τ).symm).isUnit).map (Int.castRingHom S)
end GlobalTheory.Reg.CellChart
