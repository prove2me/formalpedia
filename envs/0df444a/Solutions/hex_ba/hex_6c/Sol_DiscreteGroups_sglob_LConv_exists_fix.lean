-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.exists_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:45:42.97514+00:00
-- url     : https://prove2.me/submissions/817e14e3-a646-4f07-b733-a1410b5eb001

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_db.hex_2d.Thm_DiscreteGroups_sglob_LConv_exists_fix_congruence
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
theorem _root_.solution (x : WT (m := m) ψ) : ∃ K : Subgroup (GL (Fin m) k), IsOpen (K : Set (GL (Fin m) k)) ∧
    IsCompact (K : Set (GL (Fin m) k)) ∧ ∀ κ ∈ K, rhoW ψ κ x = x := by
  obtain ⟨r, hr⟩ := exists_fix_congruence x
  exact ⟨_, isOpen_congruenceSubgroup k m r, isCompact_congruenceSubgroup k m r, hr⟩
end DiscreteGroups.sglob.LConv
