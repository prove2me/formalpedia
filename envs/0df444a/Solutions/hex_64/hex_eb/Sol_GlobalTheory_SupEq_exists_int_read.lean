-- Prove2me | solution 1 for GlobalTheory.SupEq.exists_int_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:56.23877+00:00
-- url     : https://prove2.me/submissions/dd9a2385-d3e4-4505-a572-92816fd5f6e4

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedFormSupLatticeFullGroupStableOfEqRational
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SupEq
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (S : NX.RatDat tw)
open NX
namespace GlobalTheory.SupEq
theorem _root_.solution (i : tw.Tw) (b : Bool) (a : 𝓞 S.Ks) :
    ∃ o : tw.O i, algebraMap (tw.O i) (FractionRing (tw.O i)) o = (ιK S i b (a : S.Ks) : KB S i b) := by
  let f : S.Ks →+* FractionRing (tw.O i) := ιK S i b
  have h : IsIntegral (tw.O i) (f (a : S.Ks)) :=
    (RingOfIntegers.isIntegral_coe a).map_of_comp_eq (Int.castRingHom (tw.O i)) f (RingHom.ext_int _ _)
  exact IsIntegrallyClosed.isIntegral_iff.1 h
end GlobalTheory.SupEq
