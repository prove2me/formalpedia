-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.exists_multiWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:19.142364+00:00
-- url     : https://prove2.me/submissions/2ac4ad12-6f80-47b3-80f6-b2af7de3da7e

import Mathlib
import Definitions.hex_cb.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeffSpecAlgebraMapOfNeg
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyMultiWitOfArcWit
import Theorems.hex_6c.hex_78.Thm_GlobalTheory_LocM_FJ_nonempty_multiWit_of_arcWit
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_45.hex_8c.Thm_GlobalTheory_LocM_FJ_exists_isArc
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
    {i₀ : Idx H p} {Z : Mdl Y i₀} {F : DVF p} (t : CuspOn Z F) (hY : (Y Z.i).N4) {γ : t.Forms} (h : γ ∈ t.Dir) :
    ∃ y, Nonempty (MultiWit (Y Z.i) (withForm t.a γ h) (fun _ : Fin 1 => γ.1) (Ideal.span {PowerSeries.X})
      (PowerSeries.C (R := F.O)) (fun _ => PowerSeries.X) F.toLaurent y) := by
  obtain ⟨x, v, _, ϖ, χ, Wt, -, -, -, -, hx, -, hfl⟩ := exists_isArc t hY h
  obtain ⟨g, y, -, hy, -⟩ := exists_isFrame_of_flagAt hfl
  exact ⟨y, nonempty_multiWit_of_arcWit Wt (hy.trans hx)⟩
end GlobalTheory.LocM.FJ
