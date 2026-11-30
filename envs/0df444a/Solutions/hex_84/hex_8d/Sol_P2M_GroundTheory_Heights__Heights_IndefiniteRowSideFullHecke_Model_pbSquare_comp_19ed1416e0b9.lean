-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_pbSquare_comp_19ed1416e0b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:44.071727+00:00
-- url     : https://prove2.me/submissions/c3455583-728e-40ba-adc3-7051cd12d6b5

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {A B C D : Scheme.{0}}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
theorem _root_.solution {G : Scheme.{0}} (ψ : G ⟶ A) (t : A ⟶ B) (j : B ⟶ D) (k : A ⟶ C)
    (r : C ⟶ D) (h : t ≫ j = k ≫ r) (h' : (ψ ≫ t) ≫ j = (ψ ≫ k) ≫ r) (M : D.Modules) :
    (pbSquare (ψ ≫ t) j (ψ ≫ k) r h' M).hom =
      ((Scheme.Modules.pullbackComp ψ t).app _).inv ≫
        (Scheme.Modules.pullback ψ).map (pbSquare t j k r h M).hom ≫
          ((Scheme.Modules.pullbackComp ψ k).app _).hom := by
  have a1 := congr_arg (fun τ => τ.app M)
    (Scheme.Modules.pseudofunctor_associativity ψ t j)
  have a2 := congr_arg (fun τ => τ.app M)
    (Scheme.Modules.pseudofunctor_associativity ψ k r)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at a1 a2
  have c2 : (Scheme.Modules.pullbackComp (ψ ≫ k) r).inv.app M =
      eqToHom (by simp) ≫ (Scheme.Modules.pullbackComp ψ (k ≫ r)).inv.app M ≫
        (Scheme.Modules.pullback ψ).map ((Scheme.Modules.pullbackComp k r).inv.app M) ≫
          (Scheme.Modules.pullbackComp ψ k).hom.app ((Scheme.Modules.pullback r).obj M) := by
    rw [← cancel_mono ((Scheme.Modules.pullbackComp (ψ ≫ k) r).hom.app M)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [a2]
    simp
  simp only [pbSquare, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  rw [c2]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp ψ (t ≫ j)).inv.app M ≫
    (Scheme.Modules.pullback ψ).map ((Scheme.Modules.pullbackComp t j).inv.app M) ≫
      (Scheme.Modules.pullbackComp ψ t).hom.app ((Scheme.Modules.pullback j).obj M))]
  simp only [Category.assoc]
  rw [reassoc_of% a1]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  rw [pullbackComp_inv_congr_assoc ψ h]
  simp [Scheme.Modules.pullbackCongr]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
