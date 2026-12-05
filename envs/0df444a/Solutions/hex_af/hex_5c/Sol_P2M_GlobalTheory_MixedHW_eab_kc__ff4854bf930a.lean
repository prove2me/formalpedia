-- Prove2me | solution 1 for P2M_GlobalTheory_MixedHW_eab_kc__ff4854bf930a
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:54.936605+00:00
-- url     : https://prove2.me/submissions/f6e4fabe-413e-4645-aa49-9e88ff2f9015

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}
theorem solution (a b : Fin Q) : IsKC (Eab (.inr a) (.inr b) : Mat P Q) := by
  intro u v h; simp only [Eab, Matrix.single_apply]; split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'; exact absurd trivial h
  · rfl
