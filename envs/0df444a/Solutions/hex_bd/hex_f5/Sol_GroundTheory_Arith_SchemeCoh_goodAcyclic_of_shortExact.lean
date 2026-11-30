-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.goodAcyclic_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:49:26.331982+00:00
-- url     : https://prove2.me/submissions/7ae43b33-5e6e-411f-9d40-e5e5d5831511

import Mathlib
import Definitions.hex_cd.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Cartan
import Definitions.hex_31.hex_91.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechToDerived
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_e2.hex_15.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechLeray
import Theorems.hex_b5.hex_42.Thm_GroundTheory_Arith_SchemeCoh_surjective_of_goodAcyclic
import Theorems.hex_cb.hex_38.Thm_GroundTheory_Arith_SchemeCoh_app_exact_of_shortExact
import Theorems.hex_58.hex_41.Thm_GroundTheory_Arith_SchemeCoh_app_injective_of_shortExact
import Theorems.hex_06.hex_64.Thm_GroundTheory_Arith_SchemeCoh_comp_hom_eq_zero
import Theorems.hex_9f.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_inter_mem
import Theorems.hex_70.hex_95.Thm_P2M_GroundTheory_Arith_SchemeCoh_CechAcyclic_of_shortExact__c77d04db8925


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w w' u
variable {X : TopCat.{u}}
variable (B : Opens X → Prop) (Good : ∀ {κ : Type u}, Opens X → (κ → Opens X) → Prop)
variable {B Good} (hC : IsCoverSystem B Good)
  {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact)
include hC hS
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hF : GoodAcyclic B Good S.X₁)
    (hI : ∀ (κ : Type u) (U : κ → Opens X), CechAcyclic S.X₂.obj U) :
    GoodAcyclic B Good S.X₃ := by
  intro V hV κ _ U hU
  exact CechAcyclic.of_shortExact' U S.f.hom S.g.hom comp_hom_eq_zero
    (fun i => app_injective_of_shortExact hS _)
    (fun i y hy => app_exact_of_shortExact hS _ y hy)
    (fun i => surjective_of_goodAcyclic hC hS hF _ (hC.inter_mem V U hU i))
    (hF V hV κ U hU) (hI κ U)
end GroundTheory.Arith.SchemeCoh
