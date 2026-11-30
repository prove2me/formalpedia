-- Prove2me | solution 1 for GlobalTheory.CoverDS.HasTypes.hasParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:55.798835+00:00
-- url     : https://prove2.me/submissions/d3485ebd-0c01-4f1b-851e-61b28ee30c46

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Theorems.hex_44.hex_b4.Thm_GlobalTheory_CoverDS_vogan_add_le
import Theorems.hex_ab.hex_8a.Thm_GlobalTheory_CoverDS_HasTypes_exists_isHW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoverDS
open GlobalTheory.Published
variable {p q : ℕ} {T : GrpData p q}
namespace GlobalTheory.CoverDS
namespace HasTypes
theorem _root_.solution {R : DSRep T} {lam : Ix p q → ℚ} (hl : IsParam lam) (h : HasTypes R lam) :
    HasParam R lam := by
  refine ⟨h.exists_isHW, fun μ v hv => ?_⟩
  have h1 := vogan_add_le hl (h.2.2 μ v hv)
  have h2 : 0 ≤ ∑ c, (μ c - blattner lam c) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  linarith
end HasTypes
end GlobalTheory.CoverDS
