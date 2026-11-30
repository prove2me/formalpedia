-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_subrep_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:11.619654+00:00
-- url     : https://prove2.me/submissions/c9d8e6a2-cf3f-4e75-925e-c60e9373fdbf

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {m : ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {G : Type*} [Group G] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] {ρ₁ : Representation ℂ G V₁}
    {ρ₂ : Representation ℂ G V₂} (p : Representation.IntertwiningMap ρ₁ ρ₂)
    (hp : Function.Surjective p) (A : Subrepresentation ρ₂) :
    ∃ (D : Subrepresentation ρ₁) (r : Representation.IntertwiningMap D.toRepresentation
      A.toRepresentation), Function.Surjective r := by
  let D : Subrepresentation ρ₁ :=
    ⟨A.toSubmodule.comap p.toLinearMap, fun g x hx => by
      show p (ρ₁ g x) ∈ A.toSubmodule
      rw [Representation.IntertwiningMap.isIntertwining _ _ p]
      exact A.apply_mem_toSubmodule g hx⟩
  refine ⟨D, ⟨p.toLinearMap.restrict (p := D.toSubmodule) (q := A.toSubmodule) (fun _ hx => hx),
    fun g => LinearMap.ext fun x =>
      Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ p g x)⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨c, hc⟩ := hp x
  have hcA : p c ∈ A.toSubmodule := by
    rw [hc]
    exact hx
  exact ⟨⟨c, hcA⟩, Subtype.ext hc⟩
end GroundTheory.Automorphic.Parabolic
