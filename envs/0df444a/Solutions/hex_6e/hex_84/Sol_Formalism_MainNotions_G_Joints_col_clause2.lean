-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.col_clause2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:04:12.601138+00:00
-- url     : https://prove2.me/submissions/1301dab9-475a-4538-a570-c4fb901a8825

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_3f.hex_4f.Thm_Formalism_MainNotions_G_Joints_strip_count
import Theorems.hex_8e.hex_b7.Thm_Formalism_MainNotions_G_Joints_mem_colRange
import Theorems.hex_17.hex_3f.Thm_Formalism_MainNotions_G_Joints_path_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (i : Fin N) :
    ((colRange P.mu).filter fun c => IsUsed P.mu c i).card = d i := by
  obtain ⟨i1, i2, hs, hu⟩ := path_step P i
  exact strip_count hs (P.dom i2) (colRange P.mu) (fun a c h1 h2 => mem_colRange P.mu h1 h2) _ hu
end Formalism.MainNotions.G.Joints
