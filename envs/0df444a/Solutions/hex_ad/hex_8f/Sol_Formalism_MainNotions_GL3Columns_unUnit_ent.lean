-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.unUnit_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:00.099212+00:00
-- url     : https://prove2.me/submissions/77d5fcc6-c955-455e-ba69-e2e46e670a54

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_cc.hex_d2.Thm_Formalism_MainNotions_GL3Columns_KFTie_norm_un

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
open Formalism.MainNotions.G
namespace Formalism.MainNotions.GL3Columns
theorem _root_.solution {D : D7} {Dx : DivX D} {Tw : TwForms D} {E : KerEnt D Dx Tw} {O : ∀ u μ, LiftObj D (D.chTw u μ)}
    (h : kfAll E O) (hu : ∀ u μ w, LevFree Dx u μ w → ∃ T : KFTie E (O u μ) w, T.UnIs) : E.UnUnit := by
  intro u μ w hL i hi c c'
  obtain ⟨T, hT⟩ := hu u μ w hL
  rw [hT i hi c c']
  exact KFTie.norm_un T (h u μ w hL T).2.2 hi c c'
end Formalism.MainNotions.GL3Columns
