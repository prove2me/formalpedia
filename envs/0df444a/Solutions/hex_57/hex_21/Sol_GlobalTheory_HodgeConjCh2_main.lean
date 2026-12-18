-- Prove2me | solution 1 for GlobalTheory.HodgeConjCh2.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:42:29.372482+00:00
-- url     : https://prove2.me/submissions/772a3b0f-6324-44ca-b8d9-72a8444eeee1

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StatementPrimeFieldStatement
import Definitions.hex_98.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarizedAbelianShortExactStatement
import Definitions.hex_66.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2HodgeVanishesOfPoincare
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_degCh2_congr
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_degCh2_eq
import Theorems.hex_de.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_IsUnifBase_out
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ed.hex_87.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_degCh2_congr
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_isVB_hodge
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_09.hex_fb.Thm_GlobalTheory_T_principally_polarized_abelian_short_exact
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_T_statement_prime_field
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_34.hex_16.Thm_GlobalTheory_VB_natCast_eq_zero
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeConjCh2
namespace GlobalTheory.HodgeConjCh2
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.PoincareDeRhamDuality →
    GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.Ch2HodgeVanishes := by
  intro h₀ h₁ h₂ p _ T _ hT A _ g hA hg hc
  obtain ⟨S₁, S₂, e₁, e₂, hV, ⟨i₂⟩, ⟨i₁⟩, ⟨i₃⟩, ⟨j₁⟩, ⟨j₃⟩⟩ :=
    GlobalTheory.T.principally_polarized_abelian_short_exact h₀ h₁ h₂ p T hT A g hA hg hc
  haveI : IsIntegral T := hT.1
  have hT' : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface (ZMod p) T := ⟨hT.1, hT.2.1, hT.2.2⟩
  obtain ⟨hAdd, hDual, hFrob⟩ := GlobalTheory.T.statement_prime_field p T hT'
  have hω : GlobalTheory.VB.IsVB (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A) g := GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.isVB_hodge A hA g
  have hω' := hω.dual
  have hF := GlobalTheory.VB.IsVB.frobPull p (GlobalTheory.VB.natCast_eq_zero T p (ZMod p)) hω
  have hF' := GlobalTheory.VB.IsVB.frobPull p (GlobalTheory.VB.natCast_eq_zero T p (ZMod p)) hω'
  have a₁ := hAdd S₁ e₁ g (2 * g) g (hω.of_iso i₁.symm) hV (hω'.of_iso i₃.symm)
  have a₂ := hAdd S₂ e₂ g (2 * g) g (hF'.of_iso j₁.symm) (hV.of_iso i₂) (hF.of_iso j₃.symm)
  rw [GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr i₁, GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr i₃, hDual _ g hω] at a₁
  rw [GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr j₁, GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr j₃, hFrob _ g hω',
    hFrob _ g hω, hDual _ g hω, ← GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_congr i₂, a₁] at a₂
  have hp : (1 : ℚ) < (p : ℚ) ^ 2 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    nlinarith
  have hd : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2 (ZMod p) (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A) = 0 := by
    have : ((p : ℚ) ^ 2 - 1) * GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2 (ZMod p) (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  rw [GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.degCh2_eq hω] at hd
  rw [GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.degCh2]
  push_cast
  linarith
end GlobalTheory.HodgeConjCh2
