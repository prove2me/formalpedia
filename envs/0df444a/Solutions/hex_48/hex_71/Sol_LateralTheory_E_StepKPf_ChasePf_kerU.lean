-- Prove2me | solution 1 for LateralTheory.E.StepKPf.ChasePf.kerU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:33.473851+00:00
-- url     : https://prove2.me/submissions/5212a610-5aef-45d0-88ca-e3de17272e55

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38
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
theorem _root_.solution {q : ℕ} {D : J ⥤ Scheme.{0}} {c : Cone D} {j0 : J} {X : Scheme.{0}} {e : D.obj j0 ≅ X} {U : X.Opens}
    (hR : RC q c e U) {n i : ℤ} {k : J} (f : k ⟶ j0) (y : Ht q (sch.obj (D.obj k)) n i)
    (hy : pull _ (sch.map (c.π.app k)) _ _ y = 0) : ∃ (l : J) (a : l ⟶ k),
      pull _ (sch.map (lv D e U (a ≫ f)).ι) _ _ (pull _ (sch.map (D.map a)) _ _ y) = 0 := by
  have h0 : pull _ (sch.map (rL c e U f)) _ _ (pull _ (sch.map (lv D e U f).ι) _ _ y) = 0 := by
    rw [← pull_comp, ← Functor.map_comp, rL_ι, Functor.map_comp, pull_comp, hy, map_zero]
  obtain ⟨l, a, ha⟩ := (hR n i).2 k f _ h0
  refine ⟨l, a, ?_⟩
  rw [← pull_comp, ← Functor.map_comp, ← rD_ι, Functor.map_comp, pull_comp, ha]
end LateralTheory.E.StepKPf.ChasePf
