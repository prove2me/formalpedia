-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.on4ivF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:00:35.901245+00:00
-- url     : https://prove2.me/submissions/da103b60-f6c3-4a85-b1fb-b429a804d960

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
import Theorems.hex_c3.hex_5b.Thm_Formalism_MainNotions_WeightDegreeSizes_on4F
import Theorems.hex_20.hex_07.Thm_Formalism_MainNotions_WeightDegreeSizes_stmtJIV
import Theorems.hex_ac.hex_a0.Thm_Formalism_MainNotions_WeightDegreeSizes_jivF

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (he : 0 < eps) (ZF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), JumpSetsAlt.Prov (Fm.D x i))
    (YF : ∀ x (i : Fm.Ix x), LocF (Fm.D x i))
    {C1 CJ A A0 : ℝ} (hC1 : 0 ≤ C1) (hCJ : 0 ≤ CJ)
    (hO : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, PDVN.ONTwJ (Fm.D x i) (Fm.L x i) C1)
    (h37 : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), JumpSetsAlt.PointsLemma (Fm.D x i) (Fm.L x i) (ZF x hx i) A0 CJ A)
    (hS : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LiftParameterConditions (Fm.D x i) (Fm.L x i) (YF x i) A0)
    (hIV : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), ExponentAnyForm (Fm.D x i) (Fm.L x i) (ZF x hx i) (YF x i)) :
    ∃ XF : ∀ x (i : Fm.Ix x), LocalQuadraticParts.Loc (Fm.D x i),
      (∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.ArchimedeanSignatureMatching (Fm.D x i) (Fm.L x i) (XF x i) C 1) ∧
      ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.TwistedIndexValuationBound (Fm.D x i) (XF x i) := by
  obtain ⟨a, h37⟩ := h37
  obtain ⟨b, hS⟩ := hS
  obtain ⟨c, hIV⟩ := hIV
  obtain ⟨XF, x0, hX⟩ := jivF Fm (CJ := CJ) (A := A) ⟨max a (max b c), fun x hx h1 i =>
    stmtJIV _ _ _ _ A0 CJ A (h37 x (le_trans (le_max_left _ _) hx) h1 i)
      (hS x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) h1 i)
      (hIV x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx) h1 i)⟩
  exact ⟨XF, on4F Fm he XF hC1 hCJ hO ⟨x0, fun x hx h1 i => (hX x hx h1 i).1⟩, x0, fun x hx h1 i => (hX x hx h1 i).2⟩
end Formalism.MainNotions.WeightDegreeSizes
