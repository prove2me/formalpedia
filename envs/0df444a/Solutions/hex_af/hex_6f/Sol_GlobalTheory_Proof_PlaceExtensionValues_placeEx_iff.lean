-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.placeEx_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:43:02.294387+00:00
-- url     : https://prove2.me/submissions/6a47f807-6c0d-4630-9e00-4fa7c7eb9abd

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues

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
theorem _root_.solution {Cl : Type} (h : Cl → GA D (Vc D i)) :
    PlaceEx R i t h c' ↔ ∀ (x : A.fam.amb.FL i t) (k : Cl), ∃ v, c' v = formFn R i t x (fin _ (h k)) := by
  constructor
  · intro H x k
    obtain ⟨v, hv⟩ := H x
    exact ⟨v k, (hv k).symm⟩
  · intro H x
    choose v hv using H x
    exact ⟨v, fun k => (hv k).symm⟩
end GlobalTheory.Proof.PlaceExtensionValues
