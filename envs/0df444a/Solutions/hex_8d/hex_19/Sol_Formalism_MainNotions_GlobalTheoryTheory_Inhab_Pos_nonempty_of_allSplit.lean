-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.Inhab.Pos_nonempty_of_allSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:31.912761+00:00
-- url     : https://prove2.me/submissions/fe94b621-95f0-447a-a615-3dae3d6cafcb

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Theorems.hex_5c.hex_b8.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_Pos_nonempty
import Theorems.hex_0e.hex_6e.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_IsFrobOf_exists
import Theorems.hex_31.hex_3e.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_cc_not_mem_of_allSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.GlobalTheoryTheory.Inhab
open Formalism.BasicNotions NumberField
open Formalism.FrobeniusOrbits
open scoped Pointwise
namespace Formalism.MainNotions.GlobalTheoryTheory.Inhab
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (hs : Formalism.MainNotions.TaylorLogMetric.AllSplit D p) :
    ∃ d : ℕ, d ≠ 0 ∧ Nonempty (Formalism.MainNotions.TaylorLogMetric.Pos D p d) := by
  obtain ⟨φ, hφ⟩ := IsFrobOf_exists D p
  have : Finite (D.R.GG) := by
    have : Finite (D.R.MA) := inferInstance
    infer_instance
  exact ⟨orderOf φ, (isOfFinOrder_of_finite φ).orderOf_pos.ne', Pos_nonempty D p φ hφ (cc_not_mem_of_allSplit D p φ hφ hs)⟩
end Formalism.MainNotions.GlobalTheoryTheory.Inhab
