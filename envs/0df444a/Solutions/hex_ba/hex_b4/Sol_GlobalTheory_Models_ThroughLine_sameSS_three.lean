-- Prove2me | solution 1 for GlobalTheory.Models.ThroughLine.sameSS_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:41.601423+00:00
-- url     : https://prove2.me/submissions/d0287eeb-4eff-48fa-a860-f44b98fa9fae

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_b7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSimplePiecesStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_64.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPushOfSurjective
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityAdditiveExactSequenceStatement
import Definitions.hex_a8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHomStatement
import Definitions.hex_54.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJordanHolderThroughLine
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_AdmLoc_SameSS_congr_right
import Theorems.hex_45.hex_38.Thm_GlobalTheory_AdmLoc_SameSS_piRep
import Theorems.hex_f4.hex_25.Thm_GlobalTheory_AdmLoc_SameSS_prod
import Theorems.hex_62.hex_15.Thm_GlobalTheory_AdmLoc_SameSS_refl
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.ThroughLine
variable {k G : Type} [Field k] [Group G]
namespace GlobalTheory.Models.ThroughLine
theorem _root_.solution {s t u : ℕ} {M : Type} [AddCommGroup M] [Module k M] {π : Representation k G M}
    (C : (Fin s ⊕ Unit) ⊕ Fin t → Ob k G) (e : Fin u ≃ (Fin s ⊕ Unit) ⊕ Fin t)
    (h : SameSS π (((piRep fun a => (C (.inl (.inl a))).ρ).prod (C (.inl (.inr ()))).ρ).prod
      (piRep fun a => (C (.inr a)).ρ))) : SameSS π (piRep fun a => (C (e a)).ρ) := by
  have h1 : SameSS π (piRep fun a => (C a).ρ) := by
    refine h.congr_right
      ((((LinearEquiv.refl k _).prodCongr (LinearEquiv.piUnique k (fun a : Unit => Fin (C (.inl (.inr a))).m → k)).symm).trans
        (LinearEquiv.sumPiEquivProdPi k (Fin s) Unit (fun a => Fin (C (.inl a)).m → k)).symm).prodCongr
          (LinearEquiv.refl k _) |>.trans
        (LinearEquiv.sumPiEquivProdPi k (Fin s ⊕ Unit) (Fin t) (fun a => Fin (C a).m → k)).symm) ?_
    intro g x
    funext a
    rcases a with (a | a) | a <;> rfl
  refine h1.congr_right (LinearEquiv.piCongrLeft k (fun a => Fin (C a).m → k) e).symm ?_
  intro g x
  rfl
end GlobalTheory.Models.ThroughLine
