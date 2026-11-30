-- Prove2me | solution 1 for Formalism.MainNotions.SphericalInertData.Pend.part_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:15:47.507894+00:00
-- url     : https://prove2.me/submissions/9ea53564-dbdf-4815-a109-7c0708e32e2e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Theorems.hex_7f.hex_00.Thm_Formalism_MainNotions_SphericalInertData_Pend_part_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SphericalInertData
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Polynomial Filter
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.SphericalInertData
namespace Pend
theorem _root_.solution (hP : Pend D) {j : ℕ} {π : D.nbc.AU j} {Pa : List (Part D.naut.CG)}
    (h : IsBC D.nd D.naut D.nbc j π Pa) (p : Part D.naut.CG) (hp : p ∈ Pa) :
    D.naut.ralg p.π ∨ RalgHalf D p.π := by
  have he := fun τ => hP.part_entries h p hp τ
  rcases Int.even_or_odd ((D.R.nV : ℤ) - p.d - p.a + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    rw [hP.ralg_iff]
    intro τ
    refine ⟨(he τ).1, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := (he τ).2 x hx
    refine ⟨k + t, ?_⟩
    have ht' : ((D.R.nV : ℂ) - p.d - p.a + 1) = (t : ℂ) + t := by exact_mod_cast ht
    push_cast
    linear_combination hk + ht' / 2
  · right
    intro τ
    refine ⟨(he τ).1, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := (he τ).2 x hx
    refine ⟨k + t, ?_⟩
    have ht' : ((D.R.nV : ℂ) - p.d - p.a + 1) = 2 * (t : ℂ) + 1 := by exact_mod_cast ht
    push_cast
    linear_combination hk + ht' / 2
end Pend
end Formalism.MainNotions.SphericalInertData
