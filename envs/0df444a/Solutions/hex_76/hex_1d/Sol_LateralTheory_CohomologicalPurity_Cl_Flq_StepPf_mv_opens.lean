-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.mv_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:59.248507+00:00
-- url     : https://prove2.me/submissions/8d9bbba6-302a-4d32-a35a-77f7fb74367b

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
namespace LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
theorem _root_.solution {X : Scheme.{0}} (A B : X.Opens) :
    LateralTheory.KummerTheory.ContCut.IsMV (X.homOfLE (inf_le_left : A ⊓ B ≤ A)) (X.homOfLE inf_le_right)
      (X.homOfLE (le_sup_left : A ≤ A ⊔ B)) (X.homOfLE le_sup_right) := by
  refine ⟨inferInstance, inferInstance, isPullback_opens_inf_le _ _, fun y => ?_⟩
  have hy : y.1 ∈ A ⊔ B := y.2
  rcases (TopologicalSpace.Opens.mem_sup.1 hy) with h1 | h1
  · left
    have : y ∈ (X.homOfLE (le_sup_left : A ≤ A ⊔ B)).opensRange := by
      rw [Scheme.opensRange_homOfLE]; exact h1
    exact this
  · right
    have : y ∈ (X.homOfLE (le_sup_right : B ≤ A ⊔ B)).opensRange := by
      rw [Scheme.opensRange_homOfLE]; exact h1
    exact this
end LateralTheory.CohomologicalPurity.Cl.Flq.StepPf
