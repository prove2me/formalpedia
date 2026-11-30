-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Wf_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:29.074131+00:00
-- url     : https://prove2.me/submissions/e67647ef-bc67-491c-ab1b-cbfddab913c8

import Mathlib
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
import Definitions.hex_de.hex_3d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle} (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ}
  {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (y : WT (m := m) ψ) (g : GL (Fin m) k) : Wf ψ hψ I B y g = lam ψ hψ I B (rhoW ψ g y) := rfl
end DiscreteGroups.sglob.LConv
