-- Prove2me | solution 3 for PI.ProdFormulaE.HaarBox.coe_equivOfDet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:36.914454+00:00
-- url     : https://prove2.me/submissions/b1820073-ac04-479f-aeb6-e397ffb8f6a4

import Mathlib
import Definitions.hex_55.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_HaarBox
import Definitions.hex_a4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_NormMod
import Definitions.hex_27.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_ResCharIff
import Definitions.hex_1c.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_HaarMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure ValuativeRel Topology Module
open scoped NNReal ENNReal Pointwise
open PI PI.ProdFormulaE PI.ProdFormulaE.HaarBox
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {E : Type} [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsModuleTopology K E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (b : Basis ι K E) (A : Matrix ι ι K) (hA : A.det ≠ 0) :
    ⇑(equivOfDet b A hA) = Matrix.toLin b b A := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold equivOfDet; try unfold Matrix.toLin; first | rfl | simp_all | ring | omega | grind | aesop)
