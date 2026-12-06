-- Prove2me | solution 2 for GlobalTheory.SerSys.SuppTame.isIrreducible_of_isIrrRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:24.14748+00:00
-- url     : https://prove2.me/submissions/801bd6d2-42a4-4a33-b722-a271c56fb8ea

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtTensorTwistApply
import Definitions.hex_ce.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientComp
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffTendsto
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.SuppTame
open GlobalTheory.LocGL
namespace GlobalTheory.SerSys.SuppTame
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (h : IsIrrRep ρ) : ρ.IsIrreducible := by
  obtain ⟨hn, hW⟩ := h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => hv ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have h1 : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← e] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  · rcases hW S.toSubmodule (fun x w hw => S.apply_mem_toSubmodule x hw) with h0 | h1
    · exact Or.inl (Subrepresentation.ext (by rw [h0]; rfl))
    · exact Or.inr (Subrepresentation.ext (by rw [h1]; rfl))
end GlobalTheory.SerSys.SuppTame
