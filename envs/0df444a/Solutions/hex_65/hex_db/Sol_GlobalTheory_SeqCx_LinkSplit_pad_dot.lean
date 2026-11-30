-- Prove2me | solution 1 for GlobalTheory.SeqCx.LinkSplit.pad_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:18.539021+00:00
-- url     : https://prove2.me/submissions/36e38b2d-f07b-4e56-a1ec-76a00eea06cd

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
import Definitions.hex_8c.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainExactAtMapIff
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
import Definitions.hex_71.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInSplitSeqOfExactAtSplitSeq
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_SeqCx_LinkSplit_pad_apply_lt
import Theorems.hex_57.hex_0a.Thm_GlobalTheory_SeqCx_LinkSplit_pad_apply_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.LinkSplit
variable {R : Type} [CommRing R]
namespace GlobalTheory.SeqCx.LinkSplit
theorem _root_.solution {m N : ℕ} (h : m ≤ N) (f v : Fin m → R) :
    pad (N := N) f ⬝ᵥ pad v = f ⬝ᵥ v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : ∀ (u : Fin m → R) (i : Fin m), pad (N := m + k) u (Fin.castAdd k i) = u i :=
    fun u i => pad_apply_lt u _ i.2
  have h2 : ∀ (u : Fin m → R) (i : Fin k), pad (N := m + k) u (Fin.natAdd m i) = 0 :=
    fun u i => pad_apply_ge u _ (by simp)
  simp only [dotProduct, Fin.sum_univ_add, h1, h2, mul_zero, Finset.sum_const_zero, add_zero]
end GlobalTheory.SeqCx.LinkSplit
