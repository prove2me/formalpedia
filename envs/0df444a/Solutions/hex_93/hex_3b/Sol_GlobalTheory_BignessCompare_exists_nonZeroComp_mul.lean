-- Prove2me | solution 1 for GlobalTheory.BignessCompare.exists_nonZeroComp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:47:03.83371+00:00
-- url     : https://prove2.me/submissions/f8dc7e1d-0e6d-42b9-9c62-55ee7ba53d62

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_92.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FullTranscendenceDegree
import Definitions.hex_70.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitAndGenValInj
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NoCommonZeroOfReadings
import Definitions.hex_f3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsCompactOfDefinite
import Definitions.hex_b1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosLowerBoundSections
import Theorems.hex_08.hex_c7.Thm_Formalism_L2_Pj_ptNorm_nonneg
import Theorems.hex_e7.hex_7a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FullTranscendenceDegree_ptNorm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BignessCompare
open Formalism.L2.Pj NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.IndefiniteRowSideFullHecke.FullTranscendenceDegree (CuspAt XP Generates ptNorm l2Norm FullTrdeg SmallForm ExistsNonzeroCuspFormOfWeightPair CurveModelAt CurveModelExists
  ptNorm_nonneg)
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
namespace GlobalTheory.BignessCompare
theorem _root_.solution {u v : WeightFamilies.Wt D j} {F : B.Cusp j u} {G : B.Cusp j v} (hF : X.NonZeroComp u F)
    (hG : X.NonZeroComp v G) : ∃ H : B.Cusp j (wadd u v), X.NonZeroComp (wadd u v) H := by
  obtain ⟨H, hH⟩ := X.inc_mul u v F G
  refine ⟨H, fun w' K hK => ?_⟩
  obtain ⟨H', hH'⟩ := X.inc_mul v w' G K
  have h0 : H' = 0 := hF _ H' (by rw [← hH', ← mul_assoc, hH, hK])
  exact hG w' K (by rw [hH', h0, map_zero])
end GlobalTheory.BignessCompare
