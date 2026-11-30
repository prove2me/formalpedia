-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.pStabK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:58.964273+00:00
-- url     : https://prove2.me/submissions/612c1eff-ec90-47fd-b10b-6734a79987d7

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Theorems.hex_43.hex_6e.Thm_PositivityTheory_KB_AffineStabilizerVanishing_qel_coe
import Theorems.hex_59.hex_b9.Thm_PositivityTheory_KB_AffineStabilizerVanishing_toK_coe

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
theorem _root_.solution : PStabK := by
  intro L _ _ π hπ n r hn
  constructor
  · intro c
    apply Units.ext
    ext i j
    rw [toK_coe, stab_apply, stab_apply]
    split_ifs with h1 h2
    · rfl
    · simp
    · simp
  · apply Units.ext
    ext i j
    rw [stab_apply, qel_coe, qel_coe]
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
end PositivityTheory.KB.AffineStabilizerVanishing
