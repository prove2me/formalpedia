-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.fmOf_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:26.78032+00:00
-- url     : https://prove2.me/submissions/db687879-cdf2-4cf6-8edd-ccfad73857f3

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
import Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
variable {R R' : Ranks} {H : Host R} {H' : Host R'} {what₂ : Rows.Data R} {rows' : Rows.Data R'}
  [NumberField what₂.LL] [StarRing what₂.LL] [NumberField rows'.LL] [StarRing rows'.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {LL0' : IntermediateField ℚ rows'.LL} {N : NData R H what₂} {N' : NData R' H' rows'}
  {tw : NTw R H what₂ LL0 N} {tw' : NTw R' H' rows' LL0' N'}
variable {S : NX.RatDat tw} {S' : NX.RatDat tw'} {ι : what₂.LL →+* rows'.LL} {e : ↥LL0' ≃+* ↥LL0} {i : tw.Tw} {i' : tw'.Tw}
  {b : Bool} {κ : tw.O i ≃+* tw'.O i'} {eK : S.Ks ≃+* S'.Ks} {γ : S.G ≃* S'.G} {j j' : ℕ}
variable (s : Scal ι e i i' b κ) (q : KsIso ι eK γ (S.A j) (S'.A j'))
namespace GlobalTheory.TwInputs.Move
theorem _root_.solution (u : Module.End S.Ks (NX.FmK S j)) (u' : Module.End S'.Ks (NX.FmK S' j'))
    (hu : ∀ y : NX.FmK S j, q.φ (u y) = u' (q.φ y)) (x : NX.KB S i b ⊗[S.Ks] NX.FmK S j) :
    fmOf s q (Module.End.baseChangeHom S.Ks (NX.KB S i b) (NX.FmK S j) u x) =
      Module.End.baseChangeHom S'.Ks (NX.KB S' i' b) (NX.FmK S' j') u' (fmOf s q x) :=
  DFunLike.congr_fun (tens_ext (R := S.Ks) (K := NX.KB S i b) (M := NX.FmK S j)
    (f := (fmOf s q).toAddMonoidHom.comp (Module.End.baseChangeHom S.Ks (NX.KB S i b) (NX.FmK S j) u).toAddMonoidHom)
    (g := (Module.End.baseChangeHom S'.Ks (NX.KB S' i' b) (NX.FmK S' j') u').toAddMonoidHom.comp (fmOf s q).toAddMonoidHom)
    fun a y => congrArg (fun z : NX.FmK S' j' => ((show NX.KB S' i' b from fracEquiv κ a) ⊗ₜ[S'.Ks] z :
      NX.KB S' i' b ⊗[S'.Ks] NX.FmK S' j')) (hu y)) x
end GlobalTheory.TwInputs.Move
