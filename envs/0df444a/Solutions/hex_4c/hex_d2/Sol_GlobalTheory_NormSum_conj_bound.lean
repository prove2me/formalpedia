-- Prove2me | solution 1 for GlobalTheory.NormSum.conj_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:33.764133+00:00
-- url     : https://prove2.me/submissions/5e57efa0-b4f3-467b-b2a5-c08e314815fe

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cf.hex_93.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_IntegralLeaf_LeafINTFree
import Definitions.hex_34.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_ArchimedeanLeaf_LeafARCHFree
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPairSpherical
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open GlobalTheory GlobalTheory.NormSum
open Formalism.DivisionValues (vw conjPl)
open Formalism.PairingDivisionLocalBalance (Pl wt)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : Finset ℕ} {del : ℕ → ℝ} {b : ℝ}
namespace GlobalTheory.NormSum
theorem _root_.solution {p : ℕ} [Fact p.Prime] {z : ℂ} {r : ℝ} (hz : z ∈ Qbar) (h : ∀ lam : Qbar →+* ℂ_[p], ‖lamC lam z‖ ≤ r)
    (lam : Qbar →+* ℂ_[p]) : ‖lamC lam ((starRingEnd ℂ) z)‖ ≤ r := by
  have h1 := h (lam.comp conjQbar)
  have hz' : (starRingEnd ℂ) z ∈ Qbar := (conjQbar ⟨z, hz⟩).2
  rw [lamC, dif_pos hz] at h1
  rw [lamC, dif_pos hz']
  exact h1
end GlobalTheory.NormSum
