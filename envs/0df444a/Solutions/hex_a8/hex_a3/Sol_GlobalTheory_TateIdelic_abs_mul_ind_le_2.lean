-- Prove2me | solution 2 for GlobalTheory.TateIdelic.abs_mul_ind_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:10:45.092803+00:00
-- url     : https://prove2.me/submissions/9a5b4202-7927-4614-a1cf-d2bd4fd0f892

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_9b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIffStatement
import Definitions.hex_48.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdealStatement
import Definitions.hex_4d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetIdelesInIdealStatement
import Definitions.hex_14.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleNormIntegralFractionalIdeal
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical nonZeroDivisors TensorProduct
open GlobalTheory.Doubling (absE)
open GlobalTheory.LocIdeal (locId)
noncomputable section
open GlobalTheory GlobalTheory.TateIdelic
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (x i A B : ℝ) (hi : |i| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |x * i * (A * B)| ≤ |x * A| * B := by
  rw [_root_.abs_mul, _root_.abs_mul, _root_.abs_mul, _root_.abs_mul, _root_.abs_of_nonneg hA, _root_.abs_of_nonneg hB]
  have h1 : |x| * |i| ≤ |x| * 1 := _root_.mul_le_mul_of_nonneg_left hi (_root_.abs_nonneg x)
  have h2 := _root_.mul_le_mul_of_nonneg_right h1 (_root_.mul_nonneg hA hB)
  calc |x| * |i| * (A * B) ≤ |x| * 1 * (A * B) := h2
    _ = |x| * A * B := by ring
