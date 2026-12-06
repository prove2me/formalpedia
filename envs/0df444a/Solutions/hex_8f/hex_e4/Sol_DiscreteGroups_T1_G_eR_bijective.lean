-- Prove2me | solution 1 for DiscreteGroups.T1.G.eR_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:35:31.891298+00:00
-- url     : https://prove2.me/submissions/9a32e279-aeff-4e9b-9cb4-296297192d0a

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H
namespace DiscreteGroups.T1.G
theorem _root_.solution : Function.Bijective (eR (E := E) (n := n)) := by
  refine ⟨fun δ δ' h => Subtype.ext (Prod.ext (congrArg Subtype.val h) (GL_zero_subsingleton _ _)), fun γ => ?_⟩
  obtain ⟨γ₁, hγ⟩ := γ.2
  refine ⟨⟨((γ : GA E n), 1), ⟨(γ₁, 1), Prod.ext hγ (GL_zero_subsingleton _ _)⟩⟩, rfl⟩
end DiscreteGroups.T1.G
