-- Prove2me | solution 1 for GlobalTheory.RowEx.CarryTr.fockVectorNormalisation_of_space_eq_heq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:53:56.580016+00:00
-- url     : https://prove2.me/submissions/dfe4964e-2bcd-40a8-8638-543691818e90

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_61.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CarrySecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.CarryTr
open GlobalTheory.Mem
theorem solution {D : D7} {ψ ψ' : AddChar (AF D.host.F) ℂ} (eψ : ψ' = ψ) {θ θ' : Formalism.IndefR.Datum.InfFam D} (eθ : θ' = θ)
    {S S' T T' : HSp D} (eS : S' = S) (eT : T' = T)
    {cS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {cS' : D.what₂.Tau → Matrix (Fin S'.rank) (Fin S'.rank) ℂ} (hcS : HEq cS' cS)
    {cT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {cT' : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ} (hcT : HEq cT' cT)
    {bS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {bS' : D.what₂.Tau → Matrix (Fin S'.rank) (Fin S'.rank) ℂ} (hbS : HEq bS' bS)
    {bT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {bT' : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ} (hbT : HEq bT' bT)
    {f : Formalism.IndefR.Datum.WO S T → ℂ} {f' : Formalism.IndefR.Datum.WO S' T' → ℂ} (hf : HEq f' f)
    {e : Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank → ℂ} {e' : Formalism.MainNotions.TaylorLogMetric.VC D S'.rank T'.rank → ℂ} (he : HEq e' e)
    (c : ℂˣ) (o : ℂ →+* ℂ) (δ : ℂ)
    (h : ∀ k : FVar D T.rank S.rank →₀ ℕ, pureTensorO ψ θ S T cS cT bS bT f (MvPolynomial.monomial k 1) 0 =
      c * o ((k.prod fun v n => period δ v.1 ^ n) * Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) e)) :
    ∀ k : FVar D T'.rank S'.rank →₀ ℕ, pureTensorO ψ' θ' S' T' cS' cT' bS' bT' f' (MvPolynomial.monomial k 1) 0 =
      c * o ((k.prod fun v n => period δ v.1 ^ n) * Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) e') := by
  subst eψ eθ eS eT; cases hcS; cases hcT; cases hbS; cases hbT; cases hf; cases he; exact h
