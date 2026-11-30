-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.invariants_short_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:33:16.719613+00:00
-- url     : https://prove2.me/submissions/2930f47f-080f-4504-802e-73533487448d

import Definitions.hex_e2.hex_20.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneInvariants
import Definitions.hex_44.hex_bf.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_CompositionCaseA
import Definitions.hex_ed.hex_6a.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_WachInvariantsHolds
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Theorems.hex_eb.hex_06.Thm_Formalism_RepresentationBoundsCohomology_JN_inv_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatInvSES := by
  intro O A A₀ _ _ _ _ _ S B Δ _ _ _ IB ι pr D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ E ρ₀ ρ₁ ρ₂ M₀
    D₀' D₁' D₂' _ _ _ _ _ _ _ _ _ _ _ _ V₀ V₁ V₂ J₀ J₁ J₂ c0 c1 c2 hι hπ hsat
  obtain ⟨Gι, hGι⟩ := inv_hom E.ι J₀ J₁ c0 c1 hι
  obtain ⟨Gπ, hGπ⟩ := inv_hom E.π J₁ J₂ c1 c2 hπ
  refine ⟨{ ι := Gι, π := Gπ, ι_inj := ?_, exact := ?_, sat := ?_ }, hGι, hGπ⟩
  · intro x y hxy
    apply J₀.j_inj
    funext i
    apply E.ι_inj i
    rw [← hGι, ← hGι, hxy]
  · intro x
    constructor
    · intro hx
      have h0 : ∀ i, E.π.f i (J₁.j x i) = 0 := by
        intro i
        rw [← hGπ, hx, map_zero]
        rfl
      choose y hy using fun i => (E.exact i _).1 (h0 i)
      have hxinv : ∀ i d, ρ₁ i d (J₁.j x i) = J₁.j x i := (J₁.j_range _).2 ⟨x, rfl⟩
      have hyinv : ∀ i d, ρ₀ i d (y i) = y i := by
        intro i d
        apply E.ι_inj i
        rw [hι, hy, hxinv]
      obtain ⟨x₀, hx₀⟩ := (J₀.j_range y).1 hyinv
      refine ⟨x₀, J₁.j_inj (funext fun i => ?_)⟩
      rw [hGι, hx₀, hy]
    · rintro ⟨x₀, rfl⟩
      apply J₂.j_inj
      funext i
      rw [hGπ, hGι, map_zero]
      exact (E.exact i _).2 ⟨_, rfl⟩
  · intro x₀ hx₀
    refine (J₀.j_N _).2 fun i => hsat i _ ?_
    rw [← hGι]
    exact (J₁.j_N _).1 hx₀ i
end Formalism.RepresentationBoundsCohomology.JN
