-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.member_chain_has_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:04.962817+00:00
-- url     : https://prove2.me/submissions/ba687133-66ff-4852-afd9-78d207677910

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_2f.hex_b2.Thm_Formalism_MainNotions_GL3Theta_rhoDet_eq
import Theorems.hex_56.hex_8c.Thm_P2M_Formalism_MainNotions_GL3Theta_rhoDet__eq_9173595a7eaf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) : CarriesTupleCharacters D (D.mem u).C D.muTil (D.detCls u) := by
  intro i _
  exact ⟨fun c => rhoDet_eq D u i c, fun c => rhoDet'_eq D u i c⟩
end Formalism.MainNotions.GL3Theta
