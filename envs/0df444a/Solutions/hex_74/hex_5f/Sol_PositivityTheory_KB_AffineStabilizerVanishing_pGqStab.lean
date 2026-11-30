-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.pGqStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:37.708069+00:00
-- url     : https://prove2.me/submissions/cc70eb5a-f220-4330-a5e8-63a1b89c0ad9

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Theorems.hex_40.hex_44.Thm_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution : PGqStab := by
  intro L _ _ π hπ n r hn c
  rw [mem_Gq_iff, mem_Gq_iff]
  constructor
  · intro h i j hj hi
    have := h (Fin.castAdd r i) (Fin.castAdd r j) hj hi
    rwa [stab_apply, dif_pos ⟨i.2, j.2⟩] at this
  · intro h i j hj hi
    rw [stab_apply]
    split_ifs with h1 h2
    · exact h _ _ hj hi
    · exact absurd (congrArg Fin.val h2) (by omega)
    · exact Submodule.zero_mem _
end PositivityTheory.KB.AffineStabilizerVanishing
