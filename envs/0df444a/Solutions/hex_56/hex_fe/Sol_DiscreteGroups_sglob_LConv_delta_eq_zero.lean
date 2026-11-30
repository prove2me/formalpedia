-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.delta_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:30:43.470678+00:00
-- url     : https://prove2.me/submissions/1f25a67f-5dec-4760-8074-fd62d4607ff9

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_e2.hex_92.Thm_DiscreteGroups_sglob_LConv_coe_delta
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
theorem _root_.solution {K : Subgroup (GL (Fin m) k)} {g : GL (Fin m) k}
    (h : ¬ ∃ u ∈ unipB k (Fin m), ∃ κ ∈ K, g = u * κ) : (delta ψ K : GL (Fin m) k → ℂ) g = 0 := by
  by_cases hK : Good ψ K
  · rw [coe_delta hK, deltaFun_eq_zero h]
  · rw [delta, dif_neg hK]
    rfl
end DiscreteGroups.sglob.LConv
