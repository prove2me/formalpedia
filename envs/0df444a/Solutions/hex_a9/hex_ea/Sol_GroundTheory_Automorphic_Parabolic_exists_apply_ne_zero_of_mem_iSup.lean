-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_apply_ne_zero_of_mem_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:19:18.639934+00:00
-- url     : https://prove2.me/submissions/43e33a3e-d12c-447e-a084-3100d22b5db4

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_91.hex_06.Thm_GroundTheory_Automorphic_Parabolic_exists_retraction
import Theorems.hex_5e.hex_e4.Thm_GroundTheory_Automorphic_Parabolic_iSup_range_stable
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) F) V} {ρ : Representation ℂ (GL (Fin n) F) U}
  {ω : GL (Fin n) F → ℂ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π)
    (hsc : IsSupercuspidal π) (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ)
    (hωρ : HasCentralChar ρ ω) (s : Finset (Representation.IntertwiningMap π ρ)) :
    ∀ y ∈ ⨆ t ∈ s, LinearMap.range (t : Representation.IntertwiningMap π ρ).toLinearMap,
      y ≠ 0 → ∃ Fm : Representation.IntertwiningMap ρ π, Fm y ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y hy hy0
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hy
    exact absurd hy hy0
  | insert t s hts ih =>
    intro y hy hy0
    rw [Finset.iSup_insert] at hy
    obtain ⟨a, ⟨w, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    by_cases hyY : t w + b ∈
        ⨆ t ∈ s, LinearMap.range (t : Representation.IntertwiningMap π ρ).toLinearMap
    · exact ih _ hyY hy0
    · let Y : Subrepresentation ρ :=
        ⟨⨆ t ∈ s, LinearMap.range (t : Representation.IntertwiningMap π ρ).toLinearMap,
          fun g _ hy => iSup_range_stable s g hy⟩
      let L : Subrepresentation π :=
        ⟨Y.toSubmodule.comap t.toLinearMap, fun g x hx => by
          rw [Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply,
            Representation.IntertwiningMap.isIntertwining]
          exact Y.apply_mem_toSubmodule g hx⟩
      have hL : ∀ x, t x ∈ Y.toSubmodule → x = 0 := by
        rcases eq_bot_or_eq_top L with h | h
        · intro x hx
          have hxL : x ∈ L.toSubmodule := hx
          rw [h] at hxL
          exact (Submodule.mem_bot ℂ).1 hxL
        · exfalso
          have hwL : w ∈ L.toSubmodule := by rw [h]; exact Submodule.mem_top
          exact hyY (Y.toSubmodule.add_mem hwL hb)
      obtain ⟨Fm, hFt, hFY⟩ := exists_retraction hπ hsc hωπ hρ hωρ Y t hL
      refine ⟨Fm, ?_⟩
      rw [map_add, Representation.IntertwiningMap.toLinearMap_apply, hFt, hFY b hb, add_zero]
      rintro rfl
      exact hyY (by rw [map_zero, zero_add]; exact hb)
end GroundTheory.Automorphic.Parabolic
