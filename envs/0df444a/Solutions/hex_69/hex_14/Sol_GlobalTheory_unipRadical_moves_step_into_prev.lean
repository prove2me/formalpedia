-- Prove2me | solution 1 for GlobalTheory.unipRadical_moves_step_into_prev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:39.842863+00:00
-- url     : https://prove2.me/submissions/7f770465-37a7-4832-822b-c6c0c72ff909

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIsotropicFlagMovesStepIntoPrev
import Theorems.hex_99.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_NSet_inv_Fj
import Theorems.hex_72.hex_db.Thm_Formalism_MainNotions_BridgeLemma_mem_NSet_of_mem_N


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E]
      [TopologicalSpace E] [MeasurableSpace E] {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V]
      [Module E V] {H : Formalism.MainNotions.S.Loc.HermSp M V} {r : ℕ} (Fr : Formalism.MainNotions.S.LocNG.FrameD H r)
      (n : V ≃ₗ[E] V), n ∈ Fr.N → ∀ j : ℕ, j ≤ r → ∀ v ∈ Fr.Fj j,
        n v - v ∈ Fr.Fj (j - 1) ∧ n.symm v - v ∈ Fr.Fj (j - 1) := by
  intro F _ _ _ E _ _ _ _ M V _ _ H r Fr n hn j hj v hv
  have hs := Formalism.MainNotions.BridgeLemma.mem_NSet_of_mem_N Fr hn
  exact ⟨hs.2.1 j hj v hv, Formalism.MainNotions.BridgeLemma.NSet_inv_Fj Fr hs j hj v hv⟩
end GlobalTheory
