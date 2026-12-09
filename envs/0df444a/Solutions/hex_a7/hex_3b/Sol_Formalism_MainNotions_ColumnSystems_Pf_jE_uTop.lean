-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.jE_uTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:37:46.438746+00:00
-- url     : https://prove2.me/submissions/41d30ea3-5bb7-4ec9-bc37-dbb41a47b3de

import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_BlockYZeroLeOfBound
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
import Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {s : ℕ} (S : SegData s) (g : Fin s → ℕ) (i : Fin s) (h : S.sigma ≤ i.val) :
    jE S (fun l => g (uTop S l)) i.val = g i := by
  unfold jE
  rw [dif_pos ⟨h, i.2⟩]
  have e : uTop S ⟨i.val - S.sigma, by unfold SegData.t; have := i.2; omega⟩ = i := by
    apply Fin.ext
    show S.sigma + (i.val - S.sigma) = i.val
    omega
  show g (uTop S ⟨i.val - S.sigma, _⟩) = g i
  rw [e]
end Formalism.MainNotions.ColumnSystems.Pf
