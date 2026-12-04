-- Prove2me | solution 1 for GlobalTheory.CoverPinCompare.nonempty_frPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:11:39.886434+00:00
-- url     : https://prove2.me/submissions/4ef9d241-7a15-4fc7-aa9c-fa9b658fda57

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_df.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RayContainment
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
import Definitions.hex_5a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ShortSpanUnitOfExactValues
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_e2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjectiveOfLaws
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Theorems.hex_70.hex_81.Thm_GlobalTheory_ClsVal_Cmp_coe_incl
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_ClsVal_Cmp_eq_incl
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_ClsVal_Cmp_overBase_of_ne
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_NonIntegralFrameExample_exists_framed
import Theorems.hex_f9.hex_e4.Thm_GlobalTheory_PeriodNonempty_exists_isPeriod
import Theorems.hex_46.hex_cc.Thm_P2M_GlobalTheory_ClsVal_Cmp_spMap_comp__43316dde567d
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverPinCompare
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RayContainment
open GlobalTheory.ClsVal.Cmp (OverBase overBase_of_ne eq_incl coe_incl spMap_comp')
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
namespace GlobalTheory.CoverPinCompare
theorem _root_.solution {d : DeltaDat Xo c n} {σ : c.F →+* ℂ} {𝔣 : Ideal (𝓞 E)} {xi : Ideal (𝓞 E) →*₀ c.F}
    (h : XiValues d σ 𝔣 xi) : letI := (embCov d σ).toAlgebra; Nonempty (FrPt d.Xo₂ d.c₂ ℂ) := by
  letI := (embCov d σ).toAlgebra
  obtain ⟨⟨g, ty, hty, ⟨U⟩⟩, -⟩ := h
  let i : Fin U.n := ⟨0, U.n_pos⟩
  obtain ⟨P, hP⟩ := GlobalTheory.PeriodNonempty.exists_isPeriod E H (U.Di i) g ty (by rw [(U.sig i).1, (U.sig i).2]; exact hty)
  obtain ⟨y, -⟩ := GlobalTheory.NonIntegralFrameExample.exists_framed (c := d.c₂) (S := ℂ) (U.u i P) (U.over_σ i P hP)
  exact ⟨y⟩
end GlobalTheory.CoverPinCompare
