-- Prove2me | solution 1 for GlobalTheory.DepthBound.nabVal_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:42.032326+00:00
-- url     : https://prove2.me/submissions/bcfe3e60-50a9-4386-93d9-f80a04c5480a

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
import Theorems.hex_29.hex_06.Thm_GlobalTheory_DepthBound_const_of_canon
import Theorems.hex_6d.hex_3b.Thm_GlobalTheory_ColumnValue_dmonOf_zero_index
import Theorems.hex_34.hex_60.Thm_GlobalTheory_CrudeValue_constantCoeff_expS
import Theorems.hex_80.hex_3e.Thm_GlobalTheory_PullbackColumn_dpolyOf_monomial_one
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_QuadDeriv_constantCoeff_mapP_eq_zero
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
import Theorems.hex_7f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_nt_const_smul
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] {k : Type} [CommRing k] [Algebra ℚ k]
  [Algebra R k] (B : FB R d O) (h : PS k 2 d)
namespace GlobalTheory.DepthBound
theorem _root_.solution (hh : B.IsCanonGauge k h) (w0 : O) (q : ℕ) (f : PS k 1 d) {ι : Type} [Fintype ι]
    (u : ι → Fin d → k) : B.nabVal k h w0 q f u (MvPolynomial.monomial 0 1) = constantCoeff f := by
  have hA : ∀ b : O, WickVanishing.GP (B.actK k b) := fun b => QuadDeriv.constantCoeff_mapP_eq_zero _ _ (B.A.const b)
  have cL : constantCoeff (B.hL k h w0) = 0 :=
    WickVanishing.gt_const_ev _ (WickVanishing.pair_points_zero_constant (WickVanishing.gp_pt 0) (WickVanishing.gp_comp1 _ _ (hA w0) (WickVanishing.gp_pt 0))) h
      (const_of_canon B h hh)
  unfold FB.nabVal
  rw [PullbackColumn.dpolyOf_monomial_one, ColumnValue.dmonOf_zero_index, map_mul,
    CrudeValue.constantCoeff_expS _ (by rw [WickVanishing.nt_const_smul, cL, mul_zero]), mul_one]
end GlobalTheory.DepthBound
