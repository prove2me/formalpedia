-- Prove2me | solution 1 for GlobalTheory.LocM.LatGr.tr_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:47.558845+00:00
-- url     : https://prove2.me/submissions/4d8ee8b1-29ce-4238-acfa-48dd46945d6f

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_77.hex_1a.Thm_GlobalTheory_LocM_LatGr_linInd_of_flagAt
import Theorems.hex_3b.hex_68.Thm_GlobalTheory_LocM_LatGr_exists_diag_frames
import Theorems.hex_f5.hex_6c.Thm_GlobalTheory_LocM_LatGr_diag_ne_zero
import Theorems.hex_5e.hex_bb.Thm_GlobalTheory_LocM_LatGr_valR_tr
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_AnalyticHom_le_preimage_mono
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_44.hex_10.Thm_GlobalTheory_GradedPieces_fn_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_5b.hex_b1.Thm_GlobalTheory_LocM_LatChart_exists_frameAt
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_6c.hex_65.Thm_GlobalTheory_NormUnBor_diag_ne_zero
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b9.hex_fe.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatGr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
variable (hex : ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
  ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val)
include hex
variable (hL : HasLatFlags Z L)
include hL
namespace GlobalTheory.LocM.LatGr
theorem _root_.solution (q q' : LatChart Z L) (e e' : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) :
    q.tr q' (e + e') = q.tr q' e * q.tr q' e' := by
  refine Units.ext (fn_ext Z fun k _ x h ho => ?_)
  obtain ⟨u, hu⟩ := q.exists_frameAt (le_preimage_mono x inf_le_left h) ho
  obtain ⟨u', hu'⟩ := q'.exists_frameAt (le_preimage_mono x inf_le_right h) ho
  obtain ⟨d, hd⟩ := exists_diag_frames hL.1 hu.2.1 hu'.2.1
  rw [Units.val_mul, valR_mul x _ h, valR_tr hex q q' _ x hu hu' d hd, valR_tr hex q q' e x hu hu' d hd,
    valR_tr hex q q' e' x hu hu' d hd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact zpow_add₀ (diag_ne_zero (hd σ) (linInd_of_flagAt hu'.2.1 σ) (linInd_of_flagAt hu.2.1 σ) i) _ _
end GlobalTheory.LocM.LatGr
