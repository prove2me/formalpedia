-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.fifth_complement_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:18.814409+00:00
-- url     : https://prove2.me/submissions/df8c805f-6821-49a2-90b5-18e4718e0523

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
import Theorems.hex_df.hex_f4.Thm_Formalism_MainNotions_WeightDegreeSizes_scalarUnitary_split
import Theorems.hex_f3.hex_34.Thm_Formalism_MainNotions_WeightDegreeSizes_suShape_ne_zero
import Theorems.hex_21.hex_95.Thm_Formalism_MainNotions_ZetaProductPairs_suShape_ne_zero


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
open Formalism.BasicNotions NumberField
variable {D : D7} {T : ThetaX D}
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (X : ZetaProductPairs.Loc D T)
    (h : ZetaProductPairs.MultiplicityOneWithZeta X) (hR : ZetaProductPairs.ExchangeOfPositions X) (hB : Rows.BuDefQ D.what₂) (hZ : ZetaProductPairs.ZeDef X)
    (hS : (D.what₂.V0 D.what₂.mu0).map (D.what₂.iota D.what₂.mu0) = ⊤)
    (hA : ArchimedeanNonvanishing X) : ScalarUnitaryRows D := by
  have H := h hB hZ hS
  obtain ⟨_, U0, hU0⟩ := hR
  refine ⟨U0.symm, fun u => ?_⟩
  obtain ⟨hst, ⟨κ, κ0, hin⟩, _, s, hs, hc⟩ := H u
  obtain ⟨c, c0, hAu, hne⟩ := hA u
  obtain ⟨c', c'0, U, hU⟩ := scalarUnitary_split (ZetaProductPairs.FFm u hst) κ κ0 hin
  obtain ⟨Uu, κ', κ'0, hbes⟩ := hU0 u
  have ha : c * s⁻¹ ≠ 0 := mul_ne_zero c0 (inv_ne_zero (suShape_ne_zero u s hs))
  refine ⟨(c * s⁻¹)⁻¹ * c' * κ'⁻¹, mul_ne_zero (mul_ne_zero (inv_ne_zero ha) c'0) (inv_ne_zero κ'0),
    U.trans Uu.symm, fun φ F => ?_⟩
  rw [hbes, (hc c c0 hAu hne).1 φ F, hU, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  field_simp
end Formalism.MainNotions.WeightDegreeSizes
