-- Prove2me | solution 2 for GlobalTheory.RationalValuesObj.placeEx_on_objects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:16.319533+00:00
-- url     : https://prove2.me/submissions/a7981d5d-d9e5-4540-af39-9fb041beb480

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_85.hex_16.Thm_GlobalTheory_RationalValuesObj_placeEx_of_pins
import Theorems.hex_be.hex_3a.Thm_GlobalTheory_RationalValuesObj_exists_coefPins
import Theorems.hex_38.hex_16.Thm_GlobalTheory_RationalValuesObj_place_unique
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
namespace GlobalTheory.RationalValuesObj
theorem _root_.solution :
    ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
      R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsFam → R.IsModels →
      ∀ (i : Fin D.R.m) (K' : Type) [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ), σ'.comp jL = D.what₂.embLL →
        (∃ c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W, CoefPins R i jL σ' c') ∧
        ∀ c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W, CoefPins R i jL σ' c' →
          ∀ (t : T) (Cl : Type) [Fintype Cl] (h : Cl → GA D (Vc D i)),
            PlaceEx R i t h c' ∧ ∀ x₀ : A.fam.amb.FL i t, ∃! x, Place R i t h c' (jVx R i t x₀) x := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F hL hG hF hM i K' _ jL σ' hσ
  refine ⟨exists_coefPins R hF.tie i jL σ' hσ, fun c' hp t Cl _ h => ?_⟩
  have H := placeEx_of_pins R F hL hG hF hM i hp t h
  exact ⟨H, fun x₀ => (H x₀).imp fun x hx => ⟨hx, fun x' hx' => place_unique R i hp t h _ hx' hx⟩⟩
end GlobalTheory.RationalValuesObj
