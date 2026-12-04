-- Prove2me | solution 1 for GlobalTheory.RationalValuesObj.placeEx_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:38.844506+00:00
-- url     : https://prove2.me/submissions/a4df48a5-e085-45f1-84ae-2061be91beb6

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_fc.hex_34.Thm_GlobalTheory_RationalValues_placeEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues (IsCoefExt RationalValues RationalValuesAt ValuesIn)
open GlobalTheory.Proof.PlaceExtensionValues
open GlobalTheory GlobalTheory.RationalValuesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.RationalValuesObj
theorem _root_.solution (hL : R.toLevCh.Is A.μ0) (hG : R.IsGrp F) (hF : R.IsFam) (hM : R.IsModels) (i : Fin D.R.m)
    {K' : Type} [Field K'] {jL : D.what₂.LL →+* K'} {σ' : K' →+* ℂ} {c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W}
    (hp : CoefPins R i jL σ' c') (t : T) {Cl : Type} [Fintype Cl] (h : Cl → GA D (Vc D i)) : PlaceEx R i t h c' := by
  obtain ⟨-, _, _, _, hT, hc⟩ := hp
  exact GlobalTheory.RationalValues.placeEx R i jL σ' t h c' hM.jV hT hc hL hG.chiW hF.pl_onto hF.muVal
end GlobalTheory.RationalValuesObj
