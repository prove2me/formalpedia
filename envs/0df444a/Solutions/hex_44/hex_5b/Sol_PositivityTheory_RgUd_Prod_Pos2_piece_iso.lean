-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.piece_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:50.506987+00:00
-- url     : https://prove2.me/submissions/5b5ccd7b-4000-487a-8ea7-2ca4686d84b4

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_26.hex_f0.Thm_GlobalTheory_CompanionTheory_LeibOrd_DerivTw_tw_tw
import Theorems.hex_23.hex_fb.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_tw_prod
import Theorems.hex_36.hex_d7.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_tw_tw
import Theorems.hex_1a.hex_01.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_cast
import Theorems.hex_13.hex_c4.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_prod
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_CompanionTheory_LeibOrd_tw_cast
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_db.hex_27.Thm_GlobalTheory_CuspRep_CGu_tw_tw
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle)
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution {r t h₁ n : ℕ} (π₁ : GRep k r) (π₂ : GRep k t) (hh₁ : h₁ ≤ r) (m : ℕ) (hmt : m ≤ t)
    (hsz : (r - h₁) + (t - m) = n) (L : ℝ) (hL : (h₁ : ℝ) + (m : ℝ) = L) :
    GlobalTheory.RgGu.Leib.GIso ((((derivB ψ h₁ (π₁.cast (Nat.sub_add_cancel hh₁).symm)).tw (((m : ℕ) : ℝ) / 2)).prod
                 ((derivB ψ m (π₂.cast (Nat.sub_add_cancel hmt).symm)).tw ((h₁ : ℝ) / 2))).cast hsz)
      (((((derivB ψ h₁ (π₁.cast (Nat.sub_add_cancel hh₁).symm)).tw ((1 - (h₁ : ℝ)) / 2)).prod
        ((derivB ψ m (π₂.cast (Nat.sub_add_cancel hmt).symm)).tw ((1 - (m : ℝ)) / 2))).cast hsz).tw ((L - 1) / 2)) := by
  have e1 : (1 - (h₁ : ℝ)) / 2 + (L - 1) / 2 = ((m : ℕ) : ℝ) / 2 := by rw [← hL]; ring
  have e2 : (1 - (m : ℝ)) / 2 + (L - 1) / 2 = (h₁ : ℝ) / 2 := by rw [← hL]; ring
  have i1 := GlobalTheory.CompanionTheory.LeibOrd.Main.tw_tw (derivB ψ h₁ (π₁.cast (Nat.sub_add_cancel hh₁).symm)) ((1 - (h₁ : ℝ)) / 2)
    ((L - 1) / 2)
  rw [e1] at i1
  have i2 := GlobalTheory.CompanionTheory.LeibOrd.Main.tw_tw (derivB ψ m (π₂.cast (Nat.sub_add_cancel hmt).symm)) ((1 - (m : ℝ)) / 2)
    ((L - 1) / 2)
  rw [e2] at i2
  have iPQ := GlobalTheory.CompanionTheory.LeibOrd.giso_symm (GlobalTheory.CompanionTheory.LeibOrd.giso_trans (GlobalTheory.CompanionTheory.LeibOrd.Main.tw_prod _ _ ((L - 1) / 2))
    (GlobalTheory.CompanionTheory.LeibOrd.giso_prod i1 i2))
  exact GlobalTheory.CompanionTheory.LeibOrd.giso_trans (GlobalTheory.CompanionTheory.LeibOrd.giso_cast hsz iPQ)
    (GlobalTheory.CompanionTheory.LeibOrd.giso_symm (GlobalTheory.CompanionTheory.LeibOrd.tw_cast hsz _ _))
end PositivityTheory.RgUd.Prod.Pos2
