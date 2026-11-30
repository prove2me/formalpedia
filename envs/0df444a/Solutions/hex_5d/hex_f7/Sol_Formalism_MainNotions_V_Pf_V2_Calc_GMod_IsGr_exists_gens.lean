-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.exists_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:11:37.901063+00:00
-- url     : https://prove2.me/submissions/b19cb4e0-dda4-4ab1-956e-3ee5be1ae9c1

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod.IsGr
theorem _root_.solution {F : GMod B R k} (hF : F.IsGr 𝒜) :
    ∃ T : Finset F.M, (∀ x ∈ T, ∃ m, x ∈ F.gr m) ∧ Submodule.span R (T : Set F.M) = ⊤ := by
  have htop : Submodule.span R {x : F.M | ∃ m, x ∈ F.gr m} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ ⨆ m, F.gr m := by
      rw [hF.internal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction _
      (motive := fun y => y ∈ Submodule.span R {x : F.M | ∃ m, x ∈ F.gr m}) hy ?_ ?_ ?_
    · intro m x hx
      exact Submodule.subset_span ⟨m, hx⟩
    · exact zero_mem _
    · intro a b ha hb
      exact add_mem ha hb
  have hfg : (Submodule.span R {x : F.M | ∃ m, x ∈ F.gr m}).FG := by
    rw [htop]; exact hF.fin.fg_top
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  exact ⟨T, fun x hx => hT hx, by rw [← hspan, htop]⟩
end GMod.IsGr
end Formalism.MainNotions.V.Pf.V2.Calc
