-- Prove2me | solution 1 for Formalism.MainNotions.J.family_rank_eq_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:45.65983+00:00
-- url     : https://prove2.me/submissions/0f2bf3b9-74e1-4336-bef3-c165e571ff8a

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_29.hex_9e.Thm_Formalism_MainNotions_J_rank_at_place_eq_of_scalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RankMj (Fm.D x i) ∧ Formalism.MainNotions.SumRepresentations.Conclusion42 (Fm.D x i) ∧
      Rows.IsotInternal (Fm.D x i).what₂ ∧ LocEachLift (Fm.D x i) ∧ Formalism.MainNotions.TwistedPlaces.adm3 (Fm.L x i)) : SmallLevelRankEq Fm := by
  obtain ⟨x0, h⟩ := h
  refine ⟨x0, fun x hx i j hj => ?_⟩
  obtain ⟨hM, h42, hI, hL, h3⟩ := h x hx i
  obtain ⟨a, rfl⟩ := hL j hj
  rw [← h3 _ hj ((Fm.D x i).nd.w a) ((Fm.D x i).nd.w_tw a)]
  exact rank_at_place_eq_of_scalars (Fm.L x i) hM h42 hI a hj
end Formalism.MainNotions.J
