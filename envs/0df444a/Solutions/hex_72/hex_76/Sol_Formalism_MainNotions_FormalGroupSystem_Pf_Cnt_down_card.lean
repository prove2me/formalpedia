-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.down_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:05:15.762531+00:00
-- url     : https://prove2.me/submissions/25a4a631-5e1f-46cc-ad57-1b6eeba0398f

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_d4.hex_78.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_inj
import Theorems.hex_6d.hex_be.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_LatOf_surj
import Theorems.hex_f4.hex_29.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_edge_down_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (p n' i : ℕ) (h : Res (p : W) F) (hq : Nat.card F = p ^ n') (hq1 : 2 ≤ p ^ n')
    (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det) (Pd : Submodule W (Fin n → Qq) → Prop)
    (Pu : Submodule F (Fin n → F) → Prop) (hP : ∀ U, Pd (LatOf (W := W) g U) ↔ Pu U) :
    Nat.card {B1 : Submodule W (Fin n → Qq) // IsEdge p n' i ⟨B1, colSpan W g⟩ ∧ Pd B1} =
      Nat.card {U : Submodule F (Fin n → F) // Pu U ∧ Module.finrank F U + i = n} := by
  symm
  apply Nat.card_eq_of_bijective
    (fun U : {U : Submodule F (Fin n → F) // Pu U ∧ Module.finrank F U + i = n} =>
      (⟨LatOf (W := W) g U.1, (edge_down_iff p n' i h hq hq1 g hg U.1).2 U.2.2, (hP U.1).2 U.2.1⟩ :
        {B1 : Submodule W (Fin n → Qq) // IsEdge p n' i ⟨B1, colSpan W g⟩ ∧ Pd B1}))
  constructor
  · intro U U' he
    exact Subtype.ext (LatOf_inj h g hg (congrArg Subtype.val he))
  · rintro ⟨B1, hE, hPd⟩
    obtain ⟨U, rfl⟩ := LatOf_surj h g hg B1 hE.2.2.1 hE.2.2.2.1
    exact ⟨⟨U, (hP U).1 hPd, (edge_down_iff p n' i h hq hq1 g hg U).1 hE⟩, rfl⟩
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
