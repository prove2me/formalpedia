-- Prove2me | solution 1 for UpperTheory.V.Af.Sep.of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:11:54.527766+00:00
-- url     : https://prove2.me/submissions/365fe6aa-4f2a-4811-a749-6471e9cd2390

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {G H V V' V'' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']
variable {σ σ' : ℂ ≃+* ℂ} {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {ρ'' : Representation ℂ G V''}
namespace UpperTheory.V.Af
namespace Sep
theorem _root_.solution (f : V →ₗ[ℂ] V') (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hi : Function.Injective f) :
    Sep (RingEquiv.refl ℂ) ρ ρ' := fun x hx =>
  ⟨f.toAddMonoidHom, fun c v => map_smul f c v, hf, (map_ne_zero_iff f hi).2 hx⟩
end Sep
end UpperTheory.V.Af
