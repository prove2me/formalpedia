-- Prove2me | solution 1 for GlobalTheory.CechDR.pullHyp2_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T17:29:11.157917+00:00
-- url     : https://prove2.me/submissions/4ae977b9-0e7c-4c8b-bd59-92ea19b7e5f9

import Mathlib
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechDeRhamTotalDifferentialOneFunctionPart
import Definitions.hex_35.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechDeRhamCoefMapOneFormsRestrictAlongFunctor
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_f2.hex_86.Thm_GlobalTheory_CechDR_SemiHom_mOm_id
import Theorems.hex_7e.hex_9d.Thm_GlobalTheory_CechDR_SemiHom_oneFormMap_eq_self_of_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.CechDR
open CatCoh
universe v u v' u' v'' u''
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
  {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {C'' : Type u''} [Category.{v''} C'']
  {σ : R →+* R'} {τ : R' →+* R''} {F : C ⥤ CommAlgCat.{0} R} {F' : C' ⥤ CommAlgCat.{0} R'}
  {F'' : C'' ⥤ CommAlgCat.{0} R''} (m : CoefMap σ F F')
namespace GlobalTheory.CechDR
theorem _root_.solution (c : Hyp2 F) : pullHyp2 (CoefMap.id F) c = c := by
  obtain ⟨a, rfl⟩ := Hyp2.mk_surjective F c
  exact congrArg (Hyp2.mk F) (Subtype.ext (Tot2.ext (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ ↦ SemiHom.oneFormMap_eq_self_of_id _ (fun _ ↦ rfl) _) fun _ ↦ SemiHom.mOm_id _ (fun _ ↦ rfl) _))
end GlobalTheory.CechDR
