-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.exists_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:10:33.173757+00:00
-- url     : https://prove2.me/submissions/de8a4d9b-923f-477e-9daa-bb36eeba3b26

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution {L : SizeData₂ D} {Z : JumpSetsAlt.Prov D} {Y : LocF D} {A0 CJ A : ℝ} (h : JumpSetsAlt.PointsLemma D L Z A0 CJ A)
    (hS : LiftParameterConditions D L Y A0) :
    ∃ J : ℕ → ℕ → ℕ, JSum D L J CJ A ∧ ∀ j ∈ SizeData₂.lifts D, InclOk L Z Y j (J j) ∧ IndexOk L Z Y j (J j) := by
  classical
  have : ∀ j, ∃ Jj : ℕ → ℕ, j ∈ SizeData₂.lifts D →
      (∀ n : ℕ, ∑ l ∈ JumpSetsAlt.primesUpTo n, (Jj l : ℝ) * Real.log l ≤ JB D L CJ A) ∧ InclOk L Z Y j Jj ∧ IndexOk L Z Y j Jj :=
    fun j => by
    by_cases hj : j ∈ SizeData₂.lifts D
    · obtain ⟨J, h1, h2, h3⟩ := h _ _ _ _ _ _ _ (hS j hj)
      exact ⟨J, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hj⟩
  choose J hJ using this
  exact ⟨J, fun j hj => (hJ j hj).1, fun j hj => (hJ j hj).2⟩
end Formalism.MainNotions.WeightDegreeSizes
