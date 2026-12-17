-- Prove2me | solution 1 for GlobalTheory.CorankOneNormal.exists_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:15.127078+00:00
-- url     : https://prove2.me/submissions/e672e708-4b8f-42a7-93b0-02c2f0be2684

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Theorems.hex_29.hex_73.Thm_GlobalTheory_CorankOneNormal_exists_modification_sections
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ae.hex_70.Thm_GlobalTheory_Cartier_regAt_genericPoint
import Theorems.hex_43.hex_03.Thm_GlobalTheory_CorankOne_exists_modification_sections
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_InvertIdeal_exists_common_open
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier
open GlobalTheory.TrueGeo.SmallSec (fnMap fnMap_fnOf)
open GlobalTheory GlobalTheory.CorankOneNormal
namespace GlobalTheory.CorankOneNormal
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (A ι : Type) [Finite A] [Finite ι]
    (w : A → ι → B.X.functionField), (∀ α, ∃ i, w α i ≠ 0) →
    ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (hη : f.f (genericPoint B'.X) = genericPoint B.X),
      GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ ∀ (y : B'.X) (α : A), ∃ i, w α i ≠ 0 ∧ ∀ j, ∃ g,
        GlobalTheory.Cartier.RegAt y g ∧ g * GlobalTheory.TrueGeo.SmallSec.fnMap f.f (specializes_of_eq hη) (w α i) =
          GlobalTheory.TrueGeo.SmallSec.fnMap f.f (specializes_of_eq hη) (w α j) := by
  intro O _ _ _ _ B hn A ι _ _ w hw
  classical
  have := Fintype.ofFinite A
  choose σ₀ hσ₀ using hw
  have : Nonempty (A → ι) := ⟨σ₀⟩
  obtain ⟨N, ⟨ε⟩⟩ : ∃ N, Nonempty (Fin (N + 1) ≃ (A → ι)) := by
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := A → ι)).ne'
    exact ⟨N, ⟨(Finite.equivFinOfCardEq hN).symm⟩⟩
  let P : (A → ι) → B.X.functionField := fun σ => ∏ α, w α (σ α)
  have hP₀ : P σ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun α _ => hσ₀ α
  obtain ⟨U, hU, hr⟩ := InvertIdeal.exists_common_open (x := genericPoint B.X)
    fun i => regAt_genericPoint (P (ε i) / P σ₀)
  choose r hr using hr
  obtain ⟨B', f, hη, hN', h₀, h₃⟩ := exists_modification_sections B hU r (ε.symm σ₀)
    (fnOf_injective U hU (by rw [map_one]; refine (hr _).trans ?_; rw [ε.apply_symm_apply, div_self hP₀]))
  refine ⟨B', f, hη, hN', h₀, fun y α => ?_⟩
  obtain ⟨a, ha, hb⟩ := h₃ y
  have hr' (i) : fnOf U hU (r i) = P (ε i) / P σ₀ := hr i
  rw [hr'] at ha
  have hPa : P (ε a) ≠ 0 := left_ne_zero_of_mul (div_eq_mul_inv (P (ε a)) _ ▸ ha)
  refine ⟨ε a α, Finset.prod_ne_zero_iff.1 hPa α (Finset.mem_univ _), fun j => ?_⟩
  obtain ⟨g, hg, e⟩ := hb (ε.symm (Function.update (ε a) α j))
  refine ⟨g, hg, ?_⟩
  have e₁ : P (ε a) = w α (ε a α) * ∏ β ∈ Finset.univ.erase α, w β (ε a β) :=
    (Finset.mul_prod_erase _ (fun β => w β (ε a β)) (Finset.mem_univ α)).symm
  have e₂ : P (Function.update (ε a) α j) = w α j * ∏ β ∈ Finset.univ.erase α, w β (ε a β) := by
    refine (Finset.mul_prod_erase _ (fun β => w β (Function.update (ε a) α j β)) (Finset.mem_univ α)).symm.trans ?_
    rw [Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun β hβ => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)])
  rw [e₁, mul_div_assoc] at ha
  rw [hr', hr', ε.apply_symm_apply, e₁, e₂, mul_div_assoc, mul_div_assoc, map_mul, map_mul, ← mul_assoc] at e
  exact mul_right_cancel₀ ((map_ne_zero _).2 (right_ne_zero_of_mul ha)) e
end GlobalTheory.CorankOneNormal
