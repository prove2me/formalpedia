-- Prove2me | solution 1 for GlobalTheory.RowEx.Jet.kerRow_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:51:24.041932+00:00
-- url     : https://prove2.me/submissions/b35e0fc0-b91d-4428-a690-c548564e7d8b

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
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac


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
namespace GlobalTheory.RowEx.Jet
theorem _root_.solution (hp : X'.B.toPre = X.B.toPre) {K : Type} [Field K] (σ : K →+* ℂ) (c : ℝ) (j : ℕ) {A B : HSp X.toD7}
    {A' B' : HSp X'.toD7} {ψ ψ' θ θ' sA sA' sB sB' om om' fA fA' fB fB' uA uA' uB uB' vac vac' c0 c0' δ δ' r r' x x' y y'}
    (h1 : HEq A' A) (h2 : HEq B' B) (h3 : HEq ψ' ψ) (h4 : HEq θ' θ) (h5 : HEq sA' sA) (h6 : HEq sB' sB) (h7 : HEq om' om)
    (h8 : HEq fA' fA) (h9 : HEq fB' fB) (h10 : HEq uA' uA) (h11 : HEq uB' uB) (h12 : HEq vac' vac) (h13 : c0' = c0)
    (h14 : δ' = δ) (h15 : HEq r' r) (h16 : HEq x' x) (h17 : HEq y' y)
    (H : KerRow σ c j A B ψ θ sA sB om fA fB uA uB vac c0 δ r x y) :
    KerRow σ c j A' B' ψ' θ' sA' sB' om' fA' fB' uA' uB' vac' c0' δ' r' x' y' := by
  obtain ⟨⟨P, _⟩, _⟩ := X
  obtain ⟨⟨P', _⟩, _⟩ := X'
  cases hp
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10; cases h11; cases h12
  cases h13; cases h14; cases h15; cases h16; cases h17
  exact (by with_unfolding_all exact (H :))
end GlobalTheory.RowEx.Jet
