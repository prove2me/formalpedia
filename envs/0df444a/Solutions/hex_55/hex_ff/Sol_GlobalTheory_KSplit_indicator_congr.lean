-- Prove2me | solution 1 for GlobalTheory.KSplit.indicator_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:21.034905+00:00
-- url     : https://prove2.me/submissions/436a9d97-0e4e-4e98-a0e9-4032aad31655

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_d1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzeroStatement
import Definitions.hex_1d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunctionStatement
import Definitions.hex_f8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeftStatement
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRightStatement
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducibleStatement
import Definitions.hex_3f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSphericalVanishingAtIdentityStatement
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelEquivariantStatement
import Definitions.hex_0c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWittModelUnitaryActionStatement
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryActionStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteMapsSplitPlace
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix Filter Topology
open GlobalTheory GlobalTheory.KSplit
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a a' : ℕ} {ν α β : kˣ →* ℂˣ}
namespace GlobalTheory.KSplit
theorem _root_.solution {m n m' n' : Type} {X : Matrix m n k} {Y : Matrix m' n' k} (h : X ∈ intM k m n ↔ Y ∈ intM k m' n') :
    (intM k m n).indicator (1 : Matrix m n k → ℂ) X = (intM k m' n').indicator (1 : Matrix m' n' k → ℂ) Y := by
  by_cases hX : X ∈ intM k m n
  · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (h.1 hX)]; rfl
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (mt h.2 hX)]
end GlobalTheory.KSplit
