-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicGeo.isSum_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:18.981243+00:00
-- url     : https://prove2.me/submissions/a2053fa8-5b37-41ee-b548-3a9b3fd5eefc

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Theorems.hex_58.hex_52.Thm_CrystallineSemistableComparison_AdicGeo_lift_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
namespace CrystallineSemistableComparison.AdicGeo
theorem _root_.solution {X S Z : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (u : ∀ s, Y s ⟶ X) (f : X ⟶ S) (g : Z ⟶ S)
    (fY : ∀ s, Y s ⟶ S) (hf : ∀ s, u s ≫ f = fY s) (h : IsSum u) :
    IsSum (fun s => (pullback.lift (pullback.fst (fY s) g ≫ u s) (pullback.snd (fY s) g)
      (by rw [Category.assoc, hf, pullback.condition]) : pullback (fY s) g ⟶ pullback f g)) := by
  obtain ⟨ho, hc, hd⟩ := h
  refine ⟨fun s => (lift_facts (u s) f g (fY s) (hf s)).1 (ho s), fun x => ?_, fun s s' hss' => ?_⟩
  · obtain ⟨s, hs⟩ := hc (pullback.fst f g x)
    refine ⟨s, ?_⟩
    rw [(lift_facts (u s) f g (fY s) (hf s)).2]
    exact hs
  · rw [(lift_facts (u s) f g (fY s) (hf s)).2, (lift_facts (u s') f g (fY s') (hf s')).2]
    exact (hd s s' hss').preimage _
end CrystallineSemistableComparison.AdicGeo
