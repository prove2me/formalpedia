-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:04:32.031814+00:00
-- url     : https://prove2.me/submissions/ca1b044f-9546-496c-bd17-92e62888a8ed

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_4b.hex_eb.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_toRepresentation
import Theorems.hex_c0.hex_9a.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_prod
import Theorems.hex_c1.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_extend_of_isSupercuspidal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π) (hsc : IsSupercuspidal π)
    (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
    (Y : Subrepresentation ρ) (t : Representation.IntertwiningMap π ρ)
    (ht : ∀ x, t x ∈ Y.toSubmodule → x = 0) :
    ∃ Fm : Representation.IntertwiningMap ρ π, (∀ x, Fm (t x) = x) ∧
      ∀ y ∈ Y.toSubmodule, Fm y = 0 := by
  let j : Representation.IntertwiningMap (π.prod Y.toRepresentation) ρ :=
    t.comp (Representation.IntertwiningMap.fst ℂ π Y.toRepresentation) +
      (subrepIncl Y).comp (Representation.IntertwiningMap.snd ℂ π Y.toRepresentation)
  have hj : ∀ p : V × Y.toSubmodule, j p = t p.1 + (p.2 : U) := fun p => rfl
  have hjinj : Injective j := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hj] at hp
    have h1 : p.1 = 0 := ht p.1 (by
      rw [eq_neg_of_add_eq_zero_left hp]
      exact Y.toSubmodule.neg_mem p.2.2)
    have h2 : (p.2 : U) = 0 := by rw [h1, map_zero, zero_add] at hp; exact hp
    exact Prod.ext h1 (Subtype.ext h2)
  obtain ⟨Fm, hFm⟩ := exists_extend_of_isSupercuspidal hπ hsc hωπ
    (isSmooth_prod hπ (isSmooth_toRepresentation hρ Y)) hρ hωρ j hjinj
    (Representation.IntertwiningMap.fst ℂ π Y.toRepresentation)
  have hF : ∀ p, Fm (j p) = p.1 := fun p =>
    congrArg (fun φ : Representation.IntertwiningMap (π.prod Y.toRepresentation) π => φ p) hFm
  refine ⟨Fm, fun x => ?_, fun y hy => ?_⟩
  · have := hF (x, 0)
    rwa [hj, ZeroMemClass.coe_zero, add_zero] at this
  · have := hF (0, ⟨y, hy⟩)
    rwa [hj, map_zero, zero_add] at this
end GroundTheory.Automorphic.Parabolic
