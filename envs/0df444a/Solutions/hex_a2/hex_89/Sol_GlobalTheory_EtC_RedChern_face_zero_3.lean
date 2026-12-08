-- Prove2me | solution 3 for GlobalTheory.EtC.RedChern.face_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:07.277945+00:00
-- url     : https://prove2.me/submissions/6ac43e14-03ac-4df5-93bd-0679f3bc6133

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrFamAddTwo
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_da.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectSectionResStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedChernCocycleDegOneSubEqDifferentialStatement
import Definitions.hex_28.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedChernCocycleDegTwoSubEqDefectsStatement
import Definitions.hex_23.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedChern
set_option backward.isDefEq.respectTransparency false
theorem solution {E : Spc} {U : Scheme.{0}} (x : Sx E 2 U) : x.face 0 = x.sub 1 1 (by omega) := by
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
  | (try unfold x.face; try unfold x.sub; try unfold omega; first | rfl | simp_all | ring | omega | grind | aesop)
