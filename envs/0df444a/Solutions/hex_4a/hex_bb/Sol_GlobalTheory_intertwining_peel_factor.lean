-- Prove2me | solution 1 for GlobalTheory.intertwining_peel_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:15:14.082706+00:00
-- url     : https://prove2.me/submissions/966b7778-0d3c-4c7c-bf0f-4496b51e8264

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Representation
namespace GlobalTheory
theorem _root_.solution {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V)
    (σ : Representation ℂ H U) (θ : Representation ℂ H Y) (F : ρ.IntertwiningMap σ)
    (R S : Subrepresentation ρ) (φ : S.toRepresentation.IntertwiningMap θ) (s : S.toSubmodule)
    (hsR : (s : V) ∈ R.toSubmodule) (hs : φ s ≠ 0)
    (h : ∀ t : S.toSubmodule, (t : V) ∈ R.toSubmodule → F t = 0 → φ t = 0) :
    ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by
  classical
  let M : Submodule ℂ S.toSubmodule := R.toSubmodule.comap S.toSubmodule.subtype
  let f : M →ₗ[ℂ] U := F.toLinearMap ∘ₗ S.toSubmodule.subtype ∘ₗ M.subtype
  let ψ : M →ₗ[ℂ] Y := φ.toLinearMap ∘ₗ M.subtype
  have hker : LinearMap.ker f ≤ LinearMap.ker ψ := by
    intro m hm
    simp only [LinearMap.mem_ker] at hm ⊢
    exact h (m : S.toSubmodule) m.2 hm
  let φ0 : LinearMap.range f →ₗ[ℂ] Y :=
    (LinearMap.ker f).liftQ ψ hker ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hφ0 : ∀ m : M, φ0 ⟨f m, m, rfl⟩ = ψ m := by
    intro m
    simp only [φ0, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [f.quotKerEquivRange_symm_apply_image m ⟨m, rfl⟩]
    rfl
  let S' : Subrepresentation σ :=
    { toSubmodule := LinearMap.range f
      apply_mem_toSubmodule := by
        rintro g _ ⟨m, rfl⟩
        let t : S.toSubmodule := S.toRepresentation g (m : S.toSubmodule)
        have htM : t ∈ M := by
          show (t : V) ∈ R.toSubmodule
          exact R.apply_mem_toSubmodule g m.2
        refine ⟨⟨t, htM⟩, ?_⟩
        simp only [f, LinearMap.comp_apply, Submodule.subtype_apply]
        show F (ρ g _) = _
        rw [F.isIntertwining]; rfl }
  have hint : ∀ (g : H) (u : S'.toSubmodule),
      φ0 (S'.toRepresentation g u) = θ g (φ0 u) := by
    rintro g ⟨_, m, rfl⟩
    let t : S.toSubmodule := S.toRepresentation g (m : S.toSubmodule)
    have htM : t ∈ M := by
      show (t : V) ∈ R.toSubmodule
      exact R.apply_mem_toSubmodule g m.2
    have e1 : (S'.toRepresentation g ⟨f m, m, rfl⟩ : LinearMap.range f) = ⟨f ⟨t, htM⟩, ⟨t, htM⟩, rfl⟩ := by
      apply Subtype.ext
      show σ g (F _) = F (ρ g _)
      rw [F.isIntertwining]; rfl
    rw [e1, hφ0, hφ0]
    show φ (S.toRepresentation g _) = θ g (φ _)
    exact IntertwiningMap.isIntertwining _ _ φ g _
  refine ⟨S', ⟨φ0, fun g => by ext u; exact hint g u⟩, ?_⟩
  intro h0
  have := congrArg (fun q : S'.toRepresentation.IntertwiningMap θ => q ⟨f ⟨s, hsR⟩, ⟨s, hsR⟩, rfl⟩) h0
  simp only [IntertwiningMap.coe_zero, Pi.zero_apply] at this
  apply hs
  have e2 := hφ0 ⟨s, hsR⟩
  exact e2.symm.trans this
end GlobalTheory
