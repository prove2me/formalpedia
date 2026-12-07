-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.CopyTw.eFMove_fmCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:30.389451+00:00
-- url     : https://prove2.me/submissions/5df4daa3-6042-4d2b-8c07-0683574ad2de

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TwInputs.Move.CopyTw
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0} (h : CopyTw D D' ι e)
include h
variable {i : D.ntw.Tw} {i' : D'.ntw.Tw} (hi : HEq i i')
namespace GlobalTheory.TwInputs.Move.CopyTw
theorem _root_.solution {S : NX.RatDat D.ntw} {S' : NX.RatDat D'.ntw} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j : ℕ} {b : Bool}
    (q : KsIso ι eK γ (S.A j) (S'.A j)) (eF : D.nexp.Fm i j b ≃ₗ[FractionRing (D.ntw.O i)] NX.Fm S i j b)
    (x : D.nexp.Fm i j b) : h.eFMove hi q eF (h.fmCast hi j b x) = fmOf (h.scal hi b) q (eF x) :=
  congrArg (fun y => fmOf (h.scal hi b) q (eF y)) ((h.fmCast hi j b).symm_apply_apply x)
end GlobalTheory.TwInputs.Move.CopyTw
