-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NLam_map_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:41.050648+00:00
-- url     : https://prove2.me/submissions/62848339-020a-45fd-bf75-275414bde2a7

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_55.hex_66.Thm_Formalism_L2_SG_Pf_e_mem_Xflag
import Theorems.hex_3e.hex_b9.Thm_Formalism_L2_SG_Pf_Xflag_le_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) :
    (Xsp F).map (n : S.V →ₗ[E] S.V) = Xsp F := by
  have hle : (Xsp F).map (n : S.V →ₗ[E] S.V) ≤ Xsp F := by
    rw [Submodule.map_le_iff_le_comap]
    show Submodule.span E (Set.range F.fl.e) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    show n (F.fl.e a) ∈ Xsp F
    have h := hn.2.1 a.1 (F.fl.e a) (e_mem_Xflag F a)
    have : n (F.fl.e a) = (n (F.fl.e a) - F.fl.e a) + F.fl.e a := by abel
    rw [this]
    exact Submodule.add_mem _ (Xflag_le_X F a.1 h) (Submodule.subset_span ⟨a, rfl⟩)
  exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq n _)
end Formalism.L2.SG.Pf
