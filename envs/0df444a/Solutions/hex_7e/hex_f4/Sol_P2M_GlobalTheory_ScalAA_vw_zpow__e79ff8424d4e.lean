-- Prove2me | solution 1 for P2M_GlobalTheory_ScalAA_vw_zpow__e79ff8424d4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:43:40.780481+00:00
-- url     : https://prove2.me/submissions/44e65d28-f028-4220-820b-736edc89d722

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
import Theorems.hex_c8.hex_3d.Thm_P2M_GlobalTheory_ScalAA_vw_inv__6c1c74980976
import Theorems.hex_8d.hex_10.Thm_P2M_GlobalTheory_ScalAA_vw_pow__5ae5c572afcf
import Theorems.hex_ed.hex_d6.Thm_P2M_Formalism_DivisionValues_DivisorInequalityBounds_vw_pow__d3d9400f911c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ScalAA
open IsDedekindDomain NumberField
open Formalism.DivisionValues (vw lw)
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.ScalAA
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {a : K} (ha : a ≠ 0) (n : ℤ) : vw w (a ^ n) = n * vw w a := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, vw_pow' w ha]
  · rw [zpow_neg, zpow_natCast, vw_inv', vw_pow' w ha]; ring
end GlobalTheory.ScalAA
