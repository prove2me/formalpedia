-- Prove2me | solution 1 for GlobalTheory.RowEx.Jet.trJet_of_trFlip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:51:38.552953+00:00
-- url     : https://prove2.me/submissions/b08ba1c7-09cf-414a-a3b4-afb5f5aab942

import Mathlib
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_14.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TrJetOfTrFlip
import Theorems.hex_11.hex_50.Thm_GlobalTheory_RowEx_Jet_jetsIn_iff
import Theorems.hex_5b.hex_ba.Thm_GlobalTheory_RowEx_Jet_kerTop_congr
import Theorems.hex_8c.hex_73.Thm_GlobalTheory_RowEx_Jet_kerRow_congr
import Theorems.hex_26.hex_a7.Thm_GlobalTheory_RowEx_Jet_jets_congr
import Theorems.hex_e2.hex_61.Thm_GlobalTheory_RowEx_Jet_places_congr
import Theorems.hex_b0.hex_d9.Thm_GlobalTheory_RowEx_Jet_finEmb_congr
import Theorems.hex_15.hex_78.Thm_GlobalTheory_RowEx_Jet_sub_congr
import Theorems.hex_73.hex_5b.Thm_GlobalTheory_RowEx_Jet_corner_congr
import Theorems.hex_f1.hex_f1.Thm_GlobalTheory_RowEx_Jet_fam_congr
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.SignedHC Formalism.L2.Ker Matrix MvPolynomial
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.Jet
variable {X X' : Stages}
variable {T T' : Type} {L : LevCh X.toD7 T} {L' : LevCh X'.toD7 T'} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc}
  {G' : GridData L' sc} {W : G.Weil} {W' : G'.Weil}
namespace GlobalTheory.RowEx.Jet
theorem _root_.solution : TrFlip → TrJet := by
  intro hF X X' T T' L L' sc G G' W W' S S' μ₀ μ₀' ι hA M σ hJ t Φ' β' hβ'
  obtain ⟨Φ, hΦ⟩ := hF X X' T T' L L' sc G G' W W' S S' μ₀ μ₀' ι hA Φ'
  have hp := hA.l.pre
  have hm : X'.toD7.R.m = X.toD7.R.m := congrArg (·.R.m) hp
  obtain ⟨β, hβ⟩ := fam_congr hA hΦ t β'
  obtain ⟨h1, h2, h3, -⟩ := places_congr hp hA.g (hA.l.Q t)
  obtain ⟨e, he⟩ := sub_congr hp h1
  have hs : β ∈ S.supp (ι t) Φ := fun w => (hβ w (cast e.symm w) (cast_heq _ _)).2.2 (hβ' _)
  have row : ∀ i, HEq (G'.V (.grid i X'.toD7.R.m)) (G.V (.grid i X.toD7.R.m)) ∧
      HEq (G'.Λ (.grid i X'.toD7.R.m)) (G.Λ (.grid i X.toD7.R.m)) ∧ HEq (S'.B.β i X'.toD7.R.m) (S.B.β i X.toD7.R.m) := by
    rintro (_ | i)
    · exact corner_congr hA.l
    · rw [← hm]
      exact ⟨(hA.g.grid i _).1, (hA.g.grid i _).2, hA.s.β i _⟩
  have top : HEq (G'.V (.top X'.toD7.R.m)) (G.V (.top X.toD7.R.m)) := by
    rw [← hm]; exact (hA.g.top _).1
  have fam : ∀ {A B : ℕ → Sort _} {a : ∀ i, A i} {b : ∀ i, B i}, (∀ i, HEq (a i) (b i)) → HEq a b := fun h =>
    Function.hfunext rfl fun i j hij => by cases hij; exact h i
  refine (jetsIn_iff σ S' t Φ' β').2 (jets_congr hp (E := envOf S (ι t) Φ β) h1 h2 (Function.hfunext rfl fun i j hij => ?_)
    (Function.hfunext rfl fun i j hij => ?_) (fam fun j => (hA.g.top j).2) (fam fun i => (row i).2.1) (fam hA.s.βp)
    (fam fun i => (row i).2.2) (Function.hfunext e fun w' w h => (hβ w w' h).1) (Function.hfunext e fun w' w h => (hβ w w' h).2.1)
    (Function.hfunext e fun w' w h => (hΦ t _ _ (he w w' h) w'.2).2.1) h3 (finEmb_congr hp (row _ |>.1.trans ?_) top hA.g.topDec.1)
    (fun j hj r r' x x' y y' a b c => ?_) (fun i hi r r' x x' y y' a b c => ?_) ((jetsIn_iff σ S (ι t) Φ β).1 (hJ _ Φ β hs)))
  · cases hij; exact (hA.g.top i).1
  · cases hij; exact (row i).1
  · rw [hm]; exact HEq.rfl
  · have n1 : DefNode X'.toD7.R.m (.top j) := hj.le
    have n2 : DefNode X'.toD7.R.m (.top (j + 1)) := hj
    have n3 : DefPair X'.toD7.R.m (.top t j) := hj
    exact kerTop_congr hp σ _ j (hA.g.top _).1 (hA.g.top _).1 hA.w.ψ hA.w.θ (hA.w.cart _ n1) (hA.w.cart _ n2) (hA.w.om _ n3)
      (hA.s.fr _ n1).1 (hA.s.fr _ n2).1 (hA.s.fr _ n1).2 (hA.s.fr _ n2).2 (hA.s.vac _ n3).1 (hA.s.vac _ n3).2 hA.s.δ a b c
  · have n : ∀ k, k ≤ X'.toD7.R.m → HEq (W'.cart (.grid k X'.toD7.R.m)) (W.cart (.grid k X.toD7.R.m)) ∧
        HEq (S'.N.fr (.grid k X'.toD7.R.m)) (S.N.fr (.grid k X.toD7.R.m)) ∧
        HEq (S'.N.u (.grid k X'.toD7.R.m)).1 (S.N.u (.grid k X.toD7.R.m)).1 := fun k hk => by
      rw [← hm]
      exact ⟨hA.w.cart _ ⟨hk, rfl⟩, hA.s.fr _ ⟨hk, rfl⟩⟩
    have n3 : HEq (W'.om (.chi i X'.toD7.R.m)) (W.om (.chi i X.toD7.R.m)) ∧
        HEq (S'.Z.vac (.chi i X'.toD7.R.m)) (S.Z.vac (.chi i X.toD7.R.m)) ∧
        S'.Z.c0 (.chi i X'.toD7.R.m) = S.Z.c0 (.chi i X.toD7.R.m) := by
      rw [← hm]
      exact ⟨hA.w.om (.chi i _) ⟨hi, rfl⟩, hA.s.vac (.chi i _) ⟨hi, rfl⟩⟩
    exact kerRow_congr hp σ _ i (row _).1 (row _).1 hA.w.ψ hA.w.θ (n _ hi.le).1 (n _ hi).1 n3.1
      (n _ hi.le).2.1 (n _ hi).2.1 (n _ hi.le).2.2 (n _ hi).2.2 n3.2.1 n3.2.2 hA.s.δ a b c
end GlobalTheory.RowEx.Jet
