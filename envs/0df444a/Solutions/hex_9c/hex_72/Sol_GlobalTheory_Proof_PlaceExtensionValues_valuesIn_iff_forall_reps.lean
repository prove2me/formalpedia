-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_forall_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:42.325479+00:00
-- url     : https://prove2.me/submissions/ddbeea39-5605-4b80-b6ea-af57148bee35

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_6f.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_isReps_update
import Theorems.hex_af.hex_6f.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_iff
import Theorems.hex_83.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_of_valuesIn
import Theorems.hex_bd.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalFormValues_ValuesIn_reps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution :
    ValuesIn R i t c' ↔ ∀ (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)),
      Bridge.IsReps (Bridge.ratF (Vc D i)) (levJ R i t) (fun k => fin _ (h k)) → PlaceEx R i t h c' := by
  classical
  refine ⟨fun H Cl _ h _ => placeEx_of_valuesIn R i t c' H h, fun H x g => ?_⟩
  obtain ⟨c, hc⟩ := isReps_update (R.B.L i t).pres.reps g
  choose h hh using fun k => (finHom (Vc D i)).rangeRestrict_surjective (Function.update (R.B.L i t).pres.y c g k)
  have hr : Bridge.IsReps (Bridge.ratF (Vc D i)) (levJ R i t) (fun k => fin _ (h k)) := by
    rw [show (fun k => fin _ (h k)) = Function.update (R.B.L i t).pres.y c g from funext hh]
    exact hc
  obtain ⟨v, hv⟩ := (placeEx_iff R i t c' h).1 (@H _ (A.MtCSD i t).finCl h hr) x c
  exact ⟨v, hv.trans (congrArg _ ((hh c).trans (Function.update_self ..)))⟩
end GlobalTheory.Proof.PlaceExtensionValues
