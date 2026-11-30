-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.positivity_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:33.105365+00:00
-- url     : https://prove2.me/submissions/a9a7d68c-c8b8-48c5-bb3a-5fc2cc4da2be

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
import Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
import Theorems.hex_3d.hex_7b.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_mem_S
import Theorems.hex_85.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_step2
import Theorems.hex_1c.hex_fa.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_bad_zero
import Theorems.hex_f9.hex_2c.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_good_iff
import Theorems.hex_ce.hex_27.Thm_Formalism_MainNotions_G_GLWeightTheory_pie_step1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) : adm1 D := by
  classical
  unfold adm1
  intro n lam hlam b
  have hset : (pie_S lam b).filter (fun mu => ¬ (pie_B lam mu).Nonempty) =
      (Fintype.piFinset fun _ : Fin n => Finset.range (∑ j, lam j + b + 1)).filter
        (fun mu => Interlace lam mu ∧ ∑ j, mu j = ∑ j, lam j + b) := by
    ext mu
    rw [Finset.mem_filter, Finset.mem_filter, pie_mem_S, pie_good_iff]
    unfold Interlace
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hm : mu ∈ pie_S lam b := pie_mem_S.2 ⟨h1, h2⟩
      unfold pie_S at hm
      exact ⟨(Finset.mem_filter.1 hm).1, ⟨h1, h3⟩, h2⟩
    · rintro ⟨-, ⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [pie_step1, pie_step2,
    ← Finset.sum_filter_add_sum_filter_not (pie_S lam b) (fun mu => (pie_B lam mu).Nonempty),
    pie_bad_zero n b lam hlam, zero_add, hset]
end Formalism.MainNotions.G.GLWeightTheory
