-- Prove2me | solution 1 for GlobalTheory.FlagZ.WeightDrop.isometric_pull_detDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:49:44.71009+00:00
-- url     : https://prove2.me/submissions/7ce49bcc-fc61-4ce6-8e15-2cd4f8896443

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Theorems.hex_71.hex_9c.Thm_GlobalTheory_FlagZ_WeightDrop_isometric_pull_congr
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_FlagZ_WeightDrop_isometric_of_refines
import Theorems.hex_76.hex_f9.Thm_GlobalTheory_HermLB_refines_pull_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.FlagZ.WeightDrop
theorem _root_.solution (x : ι × Fin (N + 1)) (y : {y // y ≠ x}) :
    ((detDual (fun y : {y // y ≠ x} => y.1.1) (fun y => y.1.2) y).pull (forget x) (toZ_ext _ _)).Isometric
      (flDet y.1.1 y.1.2) := by
  refine (isometric_of_refines (HermLB.refines_pull_pull _ _ _ (forget x) (toZ_ext _ _) (toZ_ext _ _))).trans ?_
  exact isometric_pull_congr _ _ _ (comap_plEmb_π _ _ _ _ _ _ y)
end GlobalTheory.FlagZ.WeightDrop
