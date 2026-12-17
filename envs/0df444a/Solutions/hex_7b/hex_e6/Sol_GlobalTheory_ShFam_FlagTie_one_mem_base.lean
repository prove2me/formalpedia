-- Prove2me | solution 1 for GlobalTheory.ShFam.FlagTie.one_mem_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:09:47.284078+00:00
-- url     : https://prove2.me/submissions/a899de3d-85e1-4ccf-8f5b-d045820ef688

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullFlagFamilyLieCompatibleGraded
import Theorems.hex_ef.hex_da.Thm_GlobalTheory_ShFam_FlagTie_mem_O_generic
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_48.hex_a6.Thm_GlobalTheory_Algebraise_Rel_mem_iff
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_CMLattice_mem_iff
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_90.hex_48.Thm_GlobalTheory_FlagBundle_Fr_mem_iff
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_UnifCompare_mem_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.FlagTie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] {e : F ≃+* c.F}
namespace GlobalTheory.ShFam.FlagTie
theorem _root_.solution (C : FlagCpt Z e) : (1 : Mat Dw.mult C.Y.Fn) ∈ (base C).S (genericPoint C.Y.X) := by
  obtain ⟨A, hA⟩ := (base C).nonempty (genericPoint C.Y.X)
  refine (Fr.mem_iff hA).2 fun τ => ?_
  refine ⟨fun _ _ => mem_O_generic _ _, ?_, mem_O_generic _ _, fun i j hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [one_mul]
  exact (Matrix.isUnit_det_of_right_inverse (congrFun (Mat.inv_mul (Fr.det_ne hA)) τ)).ne_zero
end GlobalTheory.ShFam.FlagTie
