-- Prove2me | solution 1 for GlobalTheory.CoverDS.HasTypes.eq_of_hasParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:42:13.198256+00:00
-- url     : https://prove2.me/submissions/a32e0ef6-7aa5-4fb0-938a-6f08bd98a85d

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Theorems.hex_44.hex_b4.Thm_GlobalTheory_CoverDS_vogan_add_le
import Theorems.hex_ab.hex_8a.Thm_GlobalTheory_CoverDS_HasTypes_exists_isHW
import Theorems.hex_8f.hex_0f.Thm_GlobalTheory_SignedParTest_blattner_inj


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
theorem _root_.solution {R : DSRep T} {lam lam' : Ix p q → ℚ} (hl : IsParam lam) (hl' : IsParam lam')
    (h' : HasTypes R lam') (h : HasParam R lam) : lam = lam' := by
  obtain ⟨v, hv⟩ := h.1
  obtain ⟨w, hw⟩ := h'.exists_isHW
  have h1 := vogan_add_le hl' (h'.2.2 _ v hv)
  have h2 := h.2 _ w hw
  have h3 : ∑ c, (blattner lam c - blattner lam' c) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun c _ => sq_nonneg _)
  refine GlobalTheory.SignedParTest.blattner_inj hl hl' (funext fun c => ?_)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).1 h3 c (Finset.mem_univ c)))
end HasTypes
end GlobalTheory.CoverDS
