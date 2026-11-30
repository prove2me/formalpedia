-- Prove2me | solution 1 for LateralTheory.E.StepKPf.ChasePf.stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:34.341059+00:00
-- url     : https://prove2.me/submissions/2dd8dc1e-0986-4fb2-92b9-1dc9d19b1499

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf LateralTheory.E.StepKPf.ChasePf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.StepKPf.ChasePf
theorem _root_.solution {q : ℕ} (D : J ⥤ Scheme.{0}) {j0 : J} {X : Scheme.{0}} (e : D.obj j0 ≅ X) (U : X.Opens) {n i : ℤ}
    {k l l' : J} (f : k ⟶ j0) (y : Ht q (sch.obj (D.obj k)) n i) (a : l ⟶ k) (m : l' ⟶ l) (g : l' ⟶ k) (hg : g = m ≫ a)
    (h : pull _ (sch.map (lv D e U (a ≫ f)).ι) _ _ (pull _ (sch.map (D.map a)) _ _ y) = 0) :
    pull _ (sch.map (lv D e U (g ≫ f)).ι) _ _ (pull _ (sch.map (D.map g)) _ _ y) = 0 := by
  subst hg
  have e1 : (m ≫ a) ≫ f = m ≫ (a ≫ f) := Category.assoc _ _ _
  rw [e1, D.map_comp, Functor.map_comp, pull_comp, ← pull_comp, ← Functor.map_comp, ← rD_ι, Functor.map_comp,
    pull_comp, h, map_zero]
end LateralTheory.E.StepKPf.ChasePf
