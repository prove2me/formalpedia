-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.greedy_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:37.645516+00:00
-- url     : https://prove2.me/submissions/c78b37bd-155a-4c98-acc4-0c4fd1e15b1a

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_TestSideWords_eeN_spec
import Theorems.hex_0e.hex_9c.Thm_Formalism_MainNotions_TestSideWords_vBB_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable (D : Formalism.BasicNotions.D7) {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
  [NeZero J] [NeZero r] (K : ℕ) [NeZero K] [CharZero (KK O)] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (S : UniformizedDVR p O) (i : NIdx Dt) (y : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) :
    ∃ mu, vBB (O := O) p (eeN D K Dt i mu y) ≤ vBB (O := O) p y := by
  obtain ⟨T, hT, -⟩ := (eeN_spec D K Dt i).2 y
  rcases T.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, ?_⟩
    have hy : y = 0 := by rw [hT, hE, Finset.sum_empty]
    rw [hy, map_zero] <;> exact le_rfl
  · obtain ⟨mu, -, hinf⟩ := Finset.exists_mem_eq_inf T hne (fun mu => vBB (O := O) p (eeN D K Dt i mu y))
    refine ⟨mu, ?_⟩
    rw [← hinf]
    calc T.inf (fun mu => vBB (O := O) p (eeN D K Dt i mu y))
        ≤ vBB (O := O) p (∑ mu ∈ T, eeN D K Dt i mu y) := vBB_sum S T _
      _ = vBB (O := O) p y := by rw [← hT]
end Formalism.MainNotions.TestSideWords
