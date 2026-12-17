-- Prove2me | solution 1 for GlobalTheory.IntRealPow.vanish_real_of_vanish_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:37:33.90313+00:00
-- url     : https://prove2.me/submissions/c195bf29-b3ef-4d92-87e3-54e2c14b7be1

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishRealOfVanishInt
import Theorems.hex_71.hex_13.Thm_GlobalTheory_IntRealPow_exists_poly_eval
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt GlobalTheory.Mean4O
open scoped Classical
open GlobalTheory GlobalTheory.IntRealPow
namespace GlobalTheory.IntRealPow
theorem _root_.solution {ι : Type} [Fintype ι]
    (Φ : MvPolynomial (Option ι) ℝ →ₗ[ℝ] ℝ) (P : MvPolynomial (Option ι) ℝ) (e : ℕ)
    (h : ∀ n : ι → ℤ, Φ (P * rename some (lin fun i => (n i : ℝ)) ^ e) = 0) (β : ι → ℝ) :
    Φ (P * rename some (lin β) ^ e) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_poly_eval Φ e P
  have hQ0 : Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
    have hx' : ∀ i, ∃ n : ℤ, (n : ℝ) = x i := fun i => hx i (Set.mem_univ i)
    choose n hn using hx'
    have hxn : x = fun i => (n i : ℝ) := funext fun i => (hn i).symm
    rw [← hQ, hxn, h, map_zero]
  rw [hQ, hQ0, map_zero]
end GlobalTheory.IntRealPow
