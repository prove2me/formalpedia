-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.bd_thr_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:07:53.028554+00:00
-- url     : https://prove2.me/submissions/b7ecc5aa-c32d-4a96-95a2-21cc6b5b3276

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {s r : ℕ} (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r)
    (q : ℕ) (h : q < S.t) :
    (blockData p S aTop aPlus m b).T.thr (⟨q, Nat.lt_succ_of_lt h⟩ : Fin (S.t + 1)) =
      ((⌊((cap p S b (S.sigma + q) : ℤ) : ℝ) - m⌋ : ℤ) : WithTop ℤ) := by
  show WithTop.map _ (segmentCapacities p S b ⟨q, Nat.lt_succ_of_lt h⟩) = _
  unfold segmentCapacities
  rw [dif_pos h]
  rfl
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
