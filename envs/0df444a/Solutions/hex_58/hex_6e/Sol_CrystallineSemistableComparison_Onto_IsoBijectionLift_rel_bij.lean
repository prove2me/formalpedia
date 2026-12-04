-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.IsoBijectionLift.rel_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:33:14.038856+00:00
-- url     : https://prove2.me/submissions/7d60df90-d008-40de-a2a8-2540485a6e27

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
import Theorems.hex_ef.hex_70.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_upTo_one_iff
import Theorems.hex_01.hex_46.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_exact
import Theorems.hex_cf.hex_8b.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_surj
import Theorems.hex_6a.hex_ca.Thm_CrystallineSemistableComparison_P_five


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.IsoBijectionLift
variable {R : Type} [CommRing R]
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R}
namespace CrystallineSemistableComparison.Onto.IsoBijectionLift
theorem _root_.solution (m : CH.Mor F F' (RingHom.id R)) {U Q : ObjectProperty C} {U' Q' : ObjectProperty C'}
    (hQ : Cosieve Q) (hQ' : Cosieve Q') (h : ∀ T, U' T → U (m.G.obj T)) (h' : ∀ T, Q' T → Q (m.G.obj T))
    (hb : ∀ n, Function.Bijective ((morU m h).pull n))
    (hc : ∀ n, Function.Bijective ((morU m (U := U ⊓ Q) (U' := U' ⊓ Q')
      (fun T hT => ⟨h T hT.1, h' T hT.2⟩)).pull n)) (n : ℕ) :
    Function.Bijective ((RC.mor m hQ hQ' h h').mapH n) := by
  have hle : U ⊓ Q ≤ U := fun T hT => hT.1
  have hle' : U' ⊓ Q' ≤ U' := fun T hT => hT.1
  let ι0 : Cx.Hom (RC F U hQ) (CH.cx (U.ι ⋙ F)) (RingHom.id R) :=
    ⟨fun n => (relS (U.ι ⋙ F) (fun T => Q T.obj) n).subtype, fun n x => rfl⟩
  let ι1 : Cx.Hom (RC F' U' hQ') (CH.cx (U'.ι ⋙ F')) (RingHom.id R) :=
    ⟨fun n => (relS (U'.ι ⋙ F') (fun T => Q' T.obj) n).subtype, fun n x => rfl⟩
  have key := (CrystallineSemistableComparison.P.five ι0 (resU F hle).hom
    (fun n x y hxy => Subtype.ext hxy)
    (fun n => AffineRelativeForms.res_exact F U Q hQ hle ι0 (fun _ _ => rfl) n)
    (fun n => AffineRelativeForms.res_surj F U Q hQ hle n)
    ι1 (resU F' hle').hom
    (fun n x y hxy => Subtype.ext hxy)
    (fun n => AffineRelativeForms.res_exact F' U' Q' hQ' hle' ι1 (fun _ _ => rfl) n)
    (fun n => AffineRelativeForms.res_surj F' U' Q' hQ' hle' n)
    (RC.mor m hQ hQ' h h') (morU m h).hom
    (morU m (U := U ⊓ Q) (U' := U' ⊓ Q') (fun T hT => ⟨h T hT.1, h' T hT.2⟩)).hom
    (fun n x => rfl) (fun n x => rfl) 1).2.1
  have := key (fun n => (upTo_one_iff _).2 (hb n)) (fun n => (upTo_one_iff _).2 (hc n)) n
  rw [one_pow] at this
  exact (upTo_one_iff _).1 this
end CrystallineSemistableComparison.Onto.IsoBijectionLift
