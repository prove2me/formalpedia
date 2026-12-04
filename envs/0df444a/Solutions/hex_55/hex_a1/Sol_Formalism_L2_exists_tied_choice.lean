-- Prove2me | solution 1 for Formalism.L2.exists_tied_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:46.144145+00:00
-- url     : https://prove2.me/submissions/0533aad9-e807-4d33-b3be-30a996cc7617

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_2f.hex_d7.Thm_Formalism_L2_expPick_good
import Theorems.hex_29.hex_8b.Thm_Formalism_MainNotions_psiAt_psiAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
theorem _root_.solution (D : D7) (I : TwIn D) (Av : TwAv D) (twI : D.what₂.places.Pl → D.ntw.Tw)
    (sd : D.what₂.places.Pl → Bool) :
    ∃ (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k' : D.what₂.places.Pl → ℕ)
      (psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ),
      (∀ w w', twI w' = twI w →
        twPack D (twI w') (sd w') (Q w') (k' w') (psi' w') = twPack D (twI w) (sd w) (Q w) (k' w) (psi' w)) ∧
      ∀ w, ExpHyp D I (twI w) → ExpGood D I (avD D Av (twI w)) (twI w) ⟨Q w, k' w, BlochKatoReduction.Gen.psiAt (sd w) (psi' w)⟩ := by
  refine ⟨fun w => (expPick D I (avD D Av (twI w)) (twI w)).1, fun w => (expPick D I (avD D Av (twI w)) (twI w)).2.1,
    fun w => BlochKatoReduction.Gen.psiAt (sd w) (expPick D I (avD D Av (twI w)) (twI w)).2.2, fun w w' h => ?_, fun w hE => ?_⟩
  · unfold twPack
    rw [psiAt_psiAt, psiAt_psiAt]
    exact congrArg (fun i => (⟨i, expPick D I (avD D Av i) i⟩ : TwPack D)) h
  · have hG := expPick_good D I (avD D Av (twI w)) (twI w) hE
    rw [psiAt_psiAt]
    exact hG
end Formalism.L2
