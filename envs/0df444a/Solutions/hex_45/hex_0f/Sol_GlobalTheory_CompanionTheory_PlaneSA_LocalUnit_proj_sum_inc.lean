-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.proj_sum_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:43:04.989179+00:00
-- url     : https://prove2.me/submissions/3ab75eb3-3133-4120-98d8-796004abdf13

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
import Theorems.hex_cf.hex_69.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_ne
import Theorems.hex_7e.hex_2a.Thm_GlobalTheory_CompanionTheory_PlaneSA_proj_inc_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
variable {F : Type} [Field F] [NumberField F] {d β : F}
open Classical
namespace GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
theorem _root_.solution (T : Finset (Pl F)) (c : (u : Pl F) → Kp u) (u : Pl F) :
    proj u (∑ t ∈ T, inc t (c t)) = if u ∈ T then c u else 0 := by
  rw [map_sum]
  by_cases h : u ∈ T
  · rw [if_pos h, Finset.sum_eq_single_of_mem u h]
    · exact proj_inc_same u _
    · intro b _ hb
      exact proj_inc_ne (Ne.symm hb) _
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun t ht => proj_inc_ne (fun e : u = t => h (by rwa [e])) _
end GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
