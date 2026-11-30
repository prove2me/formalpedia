-- Prove2me | solution 1 for GlobalTheory.CommDet.eig_drop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:55:05.565295+00:00
-- url     : https://prove2.me/submissions/3caf3def-1105-4457-bb63-7418caaf8e4e

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hU : U ≠ ⊥)
    (g : Module.End ℂ V) (hg : ∀ x ∈ U, g x ∈ U) :
    ∃ μ : ℂ, finrank ℂ (U.map (g - algebraMap ℂ (Module.End ℂ V) μ)) < finrank ℂ U := by
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (g.restrict hg)
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  set f := (g - algebraMap ℂ (Module.End ℂ V) μ).comp U.subtype with hf
  have hr : LinearMap.range f = U.map (g - algebraMap ℂ (Module.End ℂ V) μ) := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
  have hz1 : g (z : V) = μ • (z : V) := by
    have h1 := congrArg Subtype.val hz.apply_eq_smul
    simpa [LinearMap.restrict_apply] using h1
  have hk : z ∈ LinearMap.ker f := by
    simp [hf, hz1]
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [hr] at hsum
  have hpos : 0 < finrank ℂ (LinearMap.ker f) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    rw [h] at hk
    exact hz.2 ((Submodule.mem_bot ℂ).mp hk)
  omega
end GlobalTheory.CommDet
