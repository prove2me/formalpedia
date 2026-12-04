-- Prove2me | solution 1 for GlobalTheory.RowEx.Jet.term_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:49:19.933339+00:00
-- url     : https://prove2.me/submissions/532b37b9-804b-42c1-becb-6882a5f3e593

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
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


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
set_option maxHeartbeats 1000000
namespace GlobalTheory.RowEx.Jet
theorem _root_.solution (hp : X'.B.toPre = X.B.toPre) {w : Pl X.toD7.host.E} {w' : Pl X'.toD7.host.E} (hw : HEq w' w)
    {Γ : Grid (Kw w)} {Γ' : Grid (Kw w')} (hs : 1 ≤ Γ.s) (hs' : 1 ≤ Γ'.s) {J J' ψ ψ' k k' e e' f f'} (h1 : HEq Γ' Γ) (h2 : HEq J' J)
    (h3 : HEq ψ' ψ) (h4 : k' = k) (h5 : e' = e) (h6 : HEq f' f) : Cosets hs' J' = Cosets hs J ∧ ∀ b b', HEq b' b →
      let u := unfTerm ψ (unitVol w) k (Reps.through hs J (stair Γ (unifAt w) e)) f b
      let u' := unfTerm ψ' (unitVol w') k' (Reps.through hs' J' (stair Γ' (unifAt w') e')) f' b'
      HEq u'.datum u.datum ∧ HEq u'.pr u.pr ∧ (u'.datum ≠ 0 → u.datum ≠ 0) := by
  obtain ⟨⟨P, _⟩, _⟩ := X
  obtain ⟨⟨P', _⟩, _⟩ := X'
  cases hp
  cases hw; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6
  refine ⟨(by with_unfolding_all exact (Eq.refl (Cosets hs J) :)), fun b b' h => ?_⟩
  cases h
  exact (by with_unfolding_all exact ((⟨HEq.rfl, HEq.rfl, id⟩ : let u := unfTerm ψ (unitVol w) k (Reps.through hs J (stair Γ (unifAt w) e)) f b
    HEq u.datum u.datum ∧ HEq u.pr u.pr ∧ (u.datum ≠ 0 → u.datum ≠ 0)) :))
end GlobalTheory.RowEx.Jet
