-- Prove2me | solution 1 for GlobalTheory.SeqCx.RowLink.form_dot_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:30:01.483901+00:00
-- url     : https://prove2.me/submissions/a1c2ed51-e4fc-4141-91bc-f99cc8993084

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_53.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSplitSeqLinkInOrthogonalEqLinkIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.RowLink
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.SeqCx.RowLink
theorem _root_.solution (γ : List ((Fin N → R) × (Fin N → R))) (hγ : γ ∈ splitSeq R N)
    (z : (Fin N → R) × (Fin N → R)) (hz : z ∈ γ) (v : Fin N → R) : z.2 ⬝ᵥ corr γ v = 0 := by
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hz
  have h : ∀ i j : Fin γ.length, (γ.get i).2 ⬝ᵥ (γ.get j).1 = if i = j then 1 else 0 := hγ
  unfold corr
  rw [dotProduct_sub, dotProduct_sum]
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin γ.length)),
      (γ.get k).2 ⬝ᵥ (((γ.get i).2 ⬝ᵥ v) • (γ.get i).1) =
        if k = i then (γ.get i).2 ⬝ᵥ v else 0 := by
    intro i _
    rw [dotProduct_smul, h k i, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq Finset.univ k, if_pos (Finset.mem_univ _),
    sub_self]
end GlobalTheory.SeqCx.RowLink
