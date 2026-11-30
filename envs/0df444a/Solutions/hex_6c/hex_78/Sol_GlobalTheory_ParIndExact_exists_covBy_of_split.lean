-- Prove2me | solution 1 for GlobalTheory.ParIndExact.exists_covBy_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:08.227741+00:00
-- url     : https://prove2.me/submissions/60f3a909-39f7-4276-a64d-76c223127057

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
open TensorProduct
namespace GlobalTheory.ParIndExact
theorem _root_.solution {L : Type} [PartialOrder L] [WellFoundedLT L] [WellFoundedGT L]
    (Q : L → L → Prop) (hself : ∀ S, ¬ Q S S)
    (hsplit : ∀ S U T, T ≤ U → U ≤ S → Q S T → Q U T ∨ Q S U) :
    ∀ S T, T ≤ S → Q S T → ∃ S' T', T' ⋖ S' ∧ Q S' T' := by
  intro S₀
  refine WellFoundedLT.induction (motive := fun S => ∀ T, T ≤ S → Q S T → ∃ S' T', T' ⋖ S' ∧ Q S' T') S₀ ?_
  intro S ihS T₀
  refine WellFoundedGT.induction (motive := fun T => T ≤ S → Q S T → ∃ S' T', T' ⋖ S' ∧ Q S' T') T₀ ?_
  intro T ihT hTS hQ
  have hne : T < S := lt_of_le_of_ne hTS (fun h => hself S (h ▸ hQ))
  by_cases hc : T ⋖ S
  · exact ⟨S, T, hc, hQ⟩
  · obtain ⟨U, hTU, hUS⟩ : ∃ U, T < U ∧ U < S := by
      by_contra hno
      exact hc ⟨hne, fun U h1 h2 => hno ⟨U, h1, h2⟩⟩
    rcases hsplit S U T hTU.le hUS.le hQ with h | h
    · exact ihS U hUS T hTU.le h
    · exact ihT U hTU hUS.le h
end GlobalTheory.ParIndExact
