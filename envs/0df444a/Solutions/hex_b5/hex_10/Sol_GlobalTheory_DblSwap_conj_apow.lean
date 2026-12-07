-- Prove2me | solution 1 for GlobalTheory.DblSwap.conj_apow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:19.031595+00:00
-- url     : https://prove2.me/submissions/9630df79-3072-4c6a-a900-e52711f7af9c

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_99.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeylElementDoubledStatement
import Definitions.hex_08.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelLocalGoodPlaceStatement
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingTheta
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DblSwap
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip
namespace GlobalTheory.DblSwap
theorem _root_.solution {F : Type} [Field F] [NumberField F] {v : Pl F} (x : (Fv F v)ˣ) (z : ℂ) (hz : starRingEnd ℂ z = z) :
    starRingEnd ℂ (apow x z) = apow x z := by
  unfold apow
  have harg : ((nabs (Fv F v) x : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (nabs_pos (Fv F v) x).le]; exact Real.pi_ne_zero.symm
  have e := Complex.cpow_conj _ z harg
  rw [hz, Complex.conj_ofReal] at e
  exact e.symm
end GlobalTheory.DblSwap
