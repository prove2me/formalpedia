-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.eq_smul_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:06:45.61796+00:00
-- url     : https://prove2.me/submissions/da47a340-7932-4380-9e1f-d55eee134c1c

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_bb.hex_64.Thm_DiscreteGroups_sglob_LConv_WT_left
import Theorems.hex_8e.hex_ec.Thm_DiscreteGroups_sglob_LConv_delta_mul
import Theorems.hex_56.hex_fe.Thm_DiscreteGroups_sglob_LConv_delta_eq_zero
import Theorems.hex_e4.hex_81.Thm_DiscreteGroups_sglob_LConv_apply_mul_of_fixed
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
theorem _root_.solution {K : Subgroup (GL (Fin m) k)} (hK : Good ψ K) (x : WT (m := m) ψ)
    (hx : ∀ κ ∈ K, rhoW ψ κ x = x)
    (hs : ∀ g, (x : GL (Fin m) k → ℂ) g ≠ 0 → ∃ u ∈ unipB k (Fin m), ∃ κ ∈ K, g = u * κ) :
    x = (x : GL (Fin m) k → ℂ) 1 • delta ψ K := by
  refine Subtype.ext (funext fun g => ?_)
  show _ = (x : GL (Fin m) k → ℂ) 1 * (delta ψ K : GL (Fin m) k → ℂ) g
  by_cases h : ∃ u ∈ unipB k (Fin m), ∃ κ ∈ K, g = u * κ
  · obtain ⟨u, hu, κ, hκ, rfl⟩ := h
    rw [delta_mul hK hu hκ, apply_mul_of_fixed (hx κ hκ), mul_comm, ← WT.left x hu, mul_one]
  · rw [delta_eq_zero h, mul_zero]
    by_contra h0
    exact h (hs g h0)
end DiscreteGroups.sglob.LConv
