-- Prove2me | solution 1 for Formalism.MainNotions.N.CohomologyScalarsVanish.cohScalarsVanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:27:04.299634+00:00
-- url     : https://prove2.me/submissions/83cd58ff-54aa-4243-9b20-42cf0081df7a

import Definitions.hex_8f.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_CohScalarsVanish
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CohomologyScalarsVanish
open ReciprocityTheory.Gal
namespace Formalism.MainNotions.N.CohomologyScalarsVanish
theorem _root_.solution : CohScalarsVanish := by
  intro n k _ G _ _ M _ _ _ _ _ _ _ rho rho' hrr hyp
  obtain ⟨h0, h1, h2⟩ := hyp
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_bot_iff] at h0 ⊢
    intro m hm
    have hm' : m ∈ H0 rho' := by
      show m ∈ rho'.invariants
      rw [Representation.mem_invariants]
      intro g
      rw [hrr]
      exact (Representation.mem_invariants _ _).1 hm g
    exact h0 hm'
  · rw [Submodule.Quotient.subsingleton_iff] at h1 ⊢
    rw [eq_top_iff] at h1 ⊢
    rintro ⟨f, hf⟩ -
    have hf' : f ∈ Z1 rho' := ⟨hf.1, fun g h => by rw [hrr]; exact hf.2 g h⟩
    obtain ⟨m, hm⟩ := h1 (Submodule.mem_top (x := (⟨f, hf'⟩ : Z1 rho')))
    refine ⟨m, ?_⟩
    funext g
    have h3 := congrFun hm g
    simp only [d0, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply] at h3 ⊢
    rw [← hrr]
    exact h3
  · rw [Submodule.Quotient.subsingleton_iff] at h2 ⊢
    rw [eq_top_iff] at h2 ⊢
    rintro ⟨f, hf⟩ -
    have hf' : f ∈ Z2 rho' := ⟨hf.1, fun g h l => by rw [hrr]; exact hf.2 g h l⟩
    obtain ⟨c, hc, hcf⟩ := h2 (Submodule.mem_top (x := (⟨f, hf'⟩ : Z2 rho')))
    refine ⟨c, hc, ?_⟩
    funext p
    have h3 := congrFun hcf p
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk] at h3 ⊢
    rw [← hrr]
    exact h3
end Formalism.MainNotions.N.CohomologyScalarsVanish
