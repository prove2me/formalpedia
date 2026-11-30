-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.bil_compR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:19:10.357156+00:00
-- url     : https://prove2.me/submissions/28577c36-1d40-4bec-8156-1b4f32e37cbf

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_67.hex_78.Thm_PositivityTheory_HtPt_Ca_bil_comp
import Theorems.hex_d5.hex_db.Thm_PositivityTheory_HtPt_Ca_comp1_identity_left
import Theorems.hex_ae.hex_71.Thm_PositivityTheory_HtPt_Ca_lin_comp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {f : PS R 2 d} (hf : AxOne f) {φ : Pt R 1 d} (hφ : Z φ) :
    bil (ev (n := 2) ![pt R d 0, comp1 φ (pt R d 1)] f) 1 1 = bil f 1 1 * lin φ 1 := by
  have h := bil_comp hf (Z_pt (R := R) (d := d) (n := 1) 0) hφ
  rw [comp1_identity_left] at h
  rw [h, (lin_comp R d φ φ hφ hφ).2.1, Matrix.transpose_one, Matrix.one_mul]
end PositivityTheory.HtPt.Ca
