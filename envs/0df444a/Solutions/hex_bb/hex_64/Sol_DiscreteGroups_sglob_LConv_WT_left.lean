-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.WT.left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:26.036956+00:00
-- url     : https://prove2.me/submissions/a10c8629-7295-4f5b-bfdb-c2d4f0f4915e

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}
namespace DiscreteGroups.sglob.LConv
namespace WT
theorem _root_.solution (x : WT (m := m) ψ) {u : GL (Fin m) k} (hu : u ∈ unipB k (Fin m)) (g : GL (Fin m) k) :
    (x : GL (Fin m) k → ℂ) (u * g) = (ψ (superDiag u) : ℂ) * (x : GL (Fin m) k → ℂ) g := x.2.1 u hu g
end WT
end DiscreteGroups.sglob.LConv
