-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.relative_determinant_of_split_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:14.49775+00:00
-- url     : https://prove2.me/submissions/30839858-d8d6-4c7a-be57-2ff7dc88cd4d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_c5.hex_16.Thm_Formalism_MainNotions_GL3Theta_powRatAll_of
import Theorems.hex_f1.hex_44.Thm_Formalism_MainNotions_GL3Theta_relDetP_of_relDetPinned

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
theorem _root_.solution (D : D7) (h : SplitModelProperties D) : Pinned D → relDetP D ∧ PowRatAll D := by
  obtain ⟨-, -, -, -, -, hn, -, hd, -⟩ := h
  rintro ⟨idl, hi⟩
  exact ⟨relDetP_of_relDetPinned D idl hi hd, powRatAll_of D idl hi hn⟩
end Formalism.MainNotions.GL3Theta
