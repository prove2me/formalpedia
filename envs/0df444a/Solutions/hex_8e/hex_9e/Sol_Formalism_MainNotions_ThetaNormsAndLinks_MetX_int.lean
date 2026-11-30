-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.MetX.int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:38.004831+00:00
-- url     : https://prove2.me/submissions/61e747a8-45eb-4d95-afc0-9f8ff61968e5

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
namespace MetX
theorem _root_.solution {D : D7} {r j p : ℕ} {Lc : ModuliIntegralCharts.Loc D r j p} {G : LiftErrorLocal.GeoX Lc} (M : MetX G) (h : M.All) :
    G.INT := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro y La
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (M.nrm_def y La 1 _).2 (by rintro _ ⟨x, rfl⟩; exact h1 y La x)
  · intro n s
    have e : Set.range (M.nAt y La (p * n) (G.pull y La n s)) = Set.range (M.nAt y La n s) := by
      ext t; constructor
      · rintro ⟨x, rfl⟩; exact ⟨M.mulP y La x, (h2 y La n s x).symm⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨x', rfl⟩ := M.mulP_surjective y La x
        exact ⟨x', h2 y La n s x'⟩
    exact IsLUB.unique (M.nrm_def y La (p * n) _) (e ▸ M.nrm_def y La n s)
  · rintro n γ s ⟨k, hk, hγ⟩
    obtain ⟨c, hc, hcs⟩ := h3 y La n
    have c1 : c γ = 1 := by
      have : c γ ^ k = 1 := by rw [← map_pow, hγ, map_one]
      exact (pow_eq_one_iff_of_nonneg (hc γ).le hk.ne').1 this
    have e : Set.range (M.nAt y La n (Lc.act y La n γ s)) = Set.range (M.nAt y La n s) := by
      ext t; constructor
      · rintro ⟨x, rfl⟩; exact ⟨M.trP y La n γ x, by rw [hcs, c1, one_mul]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(M.trP y La n γ).symm x, by rw [hcs, c1, one_mul, Equiv.apply_symm_apply]⟩
    exact IsLUB.unique (M.nrm_def y La n _) (e ▸ M.nrm_def y La n s)
  · intro n s hs DF
    exact h4 y La n s (fun x _ => ((M.nrm_def y La n s).1 ⟨x, rfl⟩).trans hs) DF
end MetX
end Formalism.MainNotions.ThetaNormsAndLinks
