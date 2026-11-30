-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.r_inS_of_isId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:47:07.137792+00:00
-- url     : https://prove2.me/submissions/3d5bd10a-eff4-4947-acc2-708676ed5198

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_84.hex_95.Thm_Formalism_MainNotions_BridgeLemma_r_e_mem
import Theorems.hex_69.hex_49.Thm_Formalism_MainNotions_BridgeLemma_r_z_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) {u : D.what₂.Word} (t : D.s.Term u u) (h : D.s.isId t) : D.s.inS t := by
  rw [X.inS_iff t]
  obtain ⟨n, hn, he, hz⟩ := (X.isId_iff t).1 h
  obtain ⟨_, h1, h2⟩ := hn
  refine ⟨fun a => ?_, ?_⟩
  · rw [← he a]
    exact h1 a.val _ (r_e_mem (X.fl t).fl a (Nat.lt_succ_self _))
  · have e : (X.fl' t).fl.z - (X.fl t).fl.z =
        (n (X.fl t).fl.z - (X.fl t).fl.z) - (n (X.fl t).fl.z - (X.fl' t).fl.z) := by abel
    rw [e]
    exact sub_mem (h2 _ (r_z_orth (X.fl t))) hz
end Formalism.MainNotions.BridgeLemma
