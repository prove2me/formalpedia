-- Prove2me | solution 1 for DualFramesAlt.SatDVR.exists_isCompl_of_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:29.762814+00:00
-- url     : https://prove2.me/submissions/7df68c6d-d980-4e42-a54a-01b2a713cacc

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
namespace DualFramesAlt.SatDVR
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (N : Submodule O M) (hsat : ∀ (a : O) (x : M), a ≠ 0 → a • x ∈ N → x ∈ N) :
    ∃ N₂ : Submodule O M, IsCompl N N₂ := by
  have : Module.IsTorsionFree O (M ⧸ N) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q h
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
        rw [Submodule.Quotient.mk_eq_zero]
        exact hsat a x ha h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id
    (Submodule.mkQ_surjective N)
  let g : M →ₗ[O] M := LinearMap.id - s ∘ₗ N.mkQ
  have hg : ∀ x, g x ∈ N := by
    intro x
    have h1 : N.mkQ (s (N.mkQ x)) = N.mkQ x := LinearMap.congr_fun hs (N.mkQ x)
    have h2 : N.mkQ (g x) = 0 := by
      simp only [g, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h1,
        sub_self]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  refine ⟨LinearMap.ker (g.codRestrict N hg), LinearMap.isCompl_of_proj fun x => ?_⟩
  apply Subtype.ext
  have hx : N.mkQ (x : M) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact x.2
  simp [g, hx]
end DualFramesAlt.SatDVR
