-- Prove2me | solution 1 for GlobalTheory.OneMapRefCompare.identity_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:53.115182+00:00
-- url     : https://prove2.me/submissions/373cfb58-a65a-4e8a-959e-130f5bfcd033

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_27.hex_1f.Thm_GlobalTheory_OneMapRefCompare_isThClsD_const
import Theorems.hex_d4.hex_98.Thm_P2M_GlobalTheory_OneMapRefCompare_adC__leftInv_30831787cd93
import Theorems.hex_21.hex_69.Thm_P2M_GlobalTheory_OneMapRefCompare_adC__smul_3f1a45de60eb
import Theorems.hex_56.hex_03.Thm_GlobalTheory_OneMapRefCompare_jFn_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_46.hex_3f.Thm_GlobalTheory_LevelEquivCompare_actLev_mem_sec
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e7.hex_f8.Thm_GlobalTheory_ObjDescent_exists_congr
import Theorems.hex_b9.hex_b9.Thm_GlobalTheory_PhaseRational_eq_of_out
import Theorems.hex_af.hex_d5.Thm_GlobalTheory_PhaseRational_mult_leftInv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  (O : OMDat T.toCore R i Unit fun _ => A.μ0) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : (R.MW i (sg0 D A)).Vec)
variable (cc : Cmp T i O.hle → ℂ)
variable (h : O.Cl' () → GA D (Vc D i))
set_option maxHeartbeats 1000000
namespace GlobalTheory.OneMapRefCompare
theorem _root_.solution (hT : LawsM T.toCore) (hL : ActLev (Xo := T.Q.Xo ((i : ℕ) + 1)) O.c' O.lev2) (hmem : R.thP_thF_mem)
    (hn : κ.n = (Vc D i).rank) (hA : ThAdIs R i A.μ0 h O.c0' v₀ (O.thAd ()))
    (hPl : ∀ x, O.Plc () x ↔ ∃ x₀, Place R i A.μ0 h O.c0' (jVx R i A.μ0 x₀) x)
    {u : O.c'.F} (hu : u ≠ 0) (hd : (O.dδ ()).cδ = (O.dδ ()).eF u • 1) (ph : ℂ) :
    GlobalTheory.PhaseRational.IdentityAt O κ cc ph ↔ (∀ k, ‖cc k‖ = 1) ∧ ‖ph‖ = 1 ∧ ∃ z ∈ Subgroup.center G,
      ∃ ze ∈ D.what₂.embLL.toRatAlgHom.fieldRange, (∃ m : ℕ, 0 < m ∧ ze ^ m = 1) ∧
        ClassSum O κ v₀ cc h κ.n ((ze * u)⁻¹ * ph) z := by
  have hdom := dom_wtA κ
  rw [hn] at hdom ⊢
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_
  rw [Unique.forall_iff]
  refine exists_congr fun ze => and_congr_right fun _ => and_congr_right fun ⟨m, hm, hz⟩ => ?_
  have h0 : ze * (u : ℂ) ≠ 0 := mul_ne_zero (fun e => by rw [e, zero_pow hm.ne'] at hz; exact zero_ne_one hz)
    (fun e => hu (Subtype.ext e))
  have key := isThClsD_const hu hd (O.w ()) (O.La ()) (O.Nc ()) (O.gam ()) (O.vol ()) (O.ep ()) O.io
  have key' := fun x f => (key x (u⁻¹ • f)).symm.trans (iff_of_eq (congrArg _ (smul_inv_smul₀ hu f)))
  constructor
  · intro H x₀ x hx
    obtain ⟨⟨f, hf, hc⟩, H2⟩ := H x ((hPl x).2 ⟨x₀, hx⟩)
    refine ⟨⟨u⁻¹ • f, Submodule.smul_mem _ _ hf, (key' x f).2 hc⟩, fun f hf hc => ?_⟩
    refine GlobalTheory.PhaseRational.eq_of_out (fun γ hγ g => congrArg (_ * ·)
      (GlobalTheory.PhaseRational.mult_leftInv (hmem i A.μ0 _) v₀ γ hγ g))
      (adC'_leftInv T i O.hle O.hV hT _ hdom cc (GlobalTheory.LevelEquivCompare.actLev_mem_sec hL z hf)) fun q => ?_
    have e := (H2 (u • f) (Submodule.smul_mem _ _ hf) ((key x f).2 hc) q).trans (jFn_eq O cc _ ze _ q)
    rw [map_smul, adC'_smul, ← mul_assoc, show O.thAd default x = _ from hA _ x hx] at e
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ h0]
    exact e
  · intro H x hx
    obtain ⟨x₀, hx⟩ := (hPl x).1 hx
    obtain ⟨⟨f, hf, hc⟩, H2⟩ := H x₀ x hx
    refine ⟨⟨u • f, Submodule.smul_mem _ _ hf, (key x f).2 hc⟩, fun f hf hc q => ?_⟩
    have e := H2 (u⁻¹ • f) (Submodule.smul_mem _ _ hf) ((key' x f).2 hc) q.out
    rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ h0, mul_assoc, ← adC'_smul, ← map_smul, smul_inv_smul₀ hu] at e
    refine Eq.trans ?_ (jFn_eq O cc _ ze _ q).symm
    rw [show O.thAd default x = _ from hA _ x hx]
    exact e
end GlobalTheory.OneMapRefCompare
