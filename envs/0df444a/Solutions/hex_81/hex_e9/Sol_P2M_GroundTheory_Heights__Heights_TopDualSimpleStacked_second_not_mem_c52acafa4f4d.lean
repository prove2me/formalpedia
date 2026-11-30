-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:46.509401+00:00
-- url     : https://prove2.me/submissions/9898d11c-36eb-4701-b6f8-2821dfda3c18

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_8a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_linForm_stackedDiag_4d9d249cf914
import Theorems.hex_bd.hex_23.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_graphMap_second_00b34ce7e397

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.TopDualSimpleStacked
theorem _root_.solution {P : Ideal (MRing (dualBlocks T))} (hP : P.IsPrime) (a : T → ℤ) {t : T}
    (h : (C (a t) * X ⟨(), t⟩ : MRing (dualBlocks T)) ∉ P) :
    graphSecond t ∉ graphIdeal P (linForm (stackedDiag a)) := by
  have := hP
  intro hm
  have h0 := RingHom.mem_ker.mp hm
  rw [graphMap_second, linForm_stackedDiag] at h0
  have hne : Ideal.Quotient.mk P (C (a t) * X ⟨(), t⟩) ≠ 0 := fun e => h (Ideal.Quotient.eq_zero_iff_mem.mp e)
  exact mul_ne_zero (fun e => hne (C_eq_zero.mp e)) (X_ne_zero _) h0
end GroundTheory.Heights₂.Heights.TopDualSimpleStacked
