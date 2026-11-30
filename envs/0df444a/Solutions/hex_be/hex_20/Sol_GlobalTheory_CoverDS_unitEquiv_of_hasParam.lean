-- Prove2me | solution 1 for GlobalTheory.CoverDS.unitEquiv_of_hasParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:52:55.667534+00:00
-- url     : https://prove2.me/submissions/e6e94d65-c394-447f-80bd-185fd4c80e11

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_88.hex_37.Thm_GlobalTheory_CoverDS_HasTypes_of_equiv
import Theorems.hex_91.hex_c7.Thm_GlobalTheory_CoverDS_HasTypes_eq_of_hasParam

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
theorem _root_.solution (H : DiscreteSeriesCover) (hn : 1 ≤ p + q) {lam : Ix p q → ℚ} (hl : IsParam lam)
    {R R' : DSRep T} (h : HasParam R lam) (h' : HasParam R' lam) : UnitEquiv R R' := by
  obtain ⟨D, hD, hE⟩ := H p q hn T
  obtain ⟨l, e⟩ := hE R
  obtain ⟨l', e'⟩ := hE R'
  have h1 := ((hD l).of_equiv e).eq_of_hasParam hl l.2 h
  have h2 := ((hD l').of_equiv e').eq_of_hasParam hl l'.2 h'
  obtain rfl : l = l' := Subtype.ext (h1.symm.trans h2)
  exact e.trans e'.symm
end GlobalTheory.CoverDS
