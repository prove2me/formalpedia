-- Prove2me | solution 1 for GlobalTheory.Eis.ConvCover.exists_int_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:13.030732+00:00
-- url     : https://prove2.me/submissions/89704aca-52ac-4dec-88b7-a729366362e4

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_4b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdeleCoverModFieldShrunkCompact
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ConvCover
namespace GlobalTheory.Eis.ConvCover
theorem _root_.solution {F : Type} [Field F] {w : InfinitePlace F} (hw : w.IsReal)
    (N : ℕ) (t : w.Completion) (ht : ‖t‖ ≤ N) :
    ∃ n ∈ Finset.Icc (-(N : ℤ)) N, ‖t - (n : w.Completion)‖ ≤ 1 := by
  have hi := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw
  set e := InfinitePlace.Completion.extensionEmbeddingOfIsReal hw with he
  have hn : ∀ s, ‖e s‖ = ‖s‖ := fun s => hi.norm_map_of_map_zero (map_zero e) s
  rw [← hn, Real.norm_eq_abs, abs_le] at ht
  refine ⟨⌊e t⌋, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · rw [Int.le_floor]; push_cast; exact ht.1
  · have : (⌊e t⌋ : ℝ) ≤ ((N : ℤ) : ℝ) := by
      push_cast; exact (Int.floor_le _).trans ht.2
    exact_mod_cast this
  · rw [← hn, map_sub, map_intCast, Real.norm_eq_abs, abs_le]
    have h1 := Int.floor_le (e t)
    have h2 := Int.lt_floor_add_one (e t)
    constructor <;> linarith
end GlobalTheory.Eis.ConvCover
