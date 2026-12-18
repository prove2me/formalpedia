-- Prove2me | solution 1 for GlobalTheory.PairCovCx.isUnit_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:53:11.283198+00:00
-- url     : https://prove2.me/submissions/38e6b56a-f7c7-417a-a907-b0ccfd3ec007

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricSetup
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramePartitionFormula
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionValueCompatible
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_ec.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeMetric
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_PairCovCx_det_block_dvd
import Theorems.hex_1b.hex_6e.Thm_GlobalTheory_PairCovCx_det_block_succ
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_25.hex_13.Thm_GlobalTheory_FlagChain_Same_le
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_91.hex_9f.Thm_GlobalTheory_FrameMove_Carried_mul_iff
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovCx
open GlobalTheory.GradedNorm GlobalTheory.FlagCovDivCore GlobalTheory.FlagCovWeight Matrix
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.PairCovCx
theorem _root_.solution {S : Matrix (Fin n) (Fin n) R} (hS : IsUnit S.det) (i : Fin n)
    (h : ∀ a b : Fin n, b < i → i ≤ a → S a b = 0) (h' : ∀ a : Fin n, i < a → S a i = 0) :
    IsUnit (S.submatrix (Fin.castLE i.2.le) (Fin.castLE i.2.le) : Matrix (Fin i) (Fin i) R).det ∧ IsUnit (S i i) := by
  have := isUnit_of_dvd_unit (det_block_dvd S (k := i + 1) i.2 fun a b hb ha => by
    rcases (Nat.lt_succ_iff.1 hb).lt_or_eq with hb | hb
    · exact h a b hb (Nat.le_of_succ_le ha)
    · rw [Fin.ext hb]; exact h' a ha) hS
  rw [det_block_succ S i fun b hb => h i b hb le_rfl] at this
  exact IsUnit.mul_iff.1 this
end GlobalTheory.PairCovCx
