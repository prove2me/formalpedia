-- Prove2me | solution 1 for Formalism.MainNotions.AlgebraicJets.llKer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:15:20.274586+00:00
-- url     : https://prove2.me/submissions/47142068-8ed8-4e18-a1c0-6cfeb4c2fbee

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_a0.hex_61.Thm_Formalism_MainNotions_AlgebraicJets_kRat_iff_entIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.AlgebraicJets
theorem _root_.solution (D : D7) (Tw : TwForms D) : LLKer D Tw ↔ kRat D ∧ kRatTw D Tw := by
  unfold LLKer kRatTw StandardLatticesGL3.kRat
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun u i hi => (kRat_iff_entIn _ i).2 (h1 u i hi), fun u w i hi => (kRat_iff_entIn _ i).2 (h2 u w i hi)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun u i hi => (kRat_iff_entIn _ i).1 (h1 u i hi), fun u w i hi => (kRat_iff_entIn _ i).1 (h2 u w i hi)⟩
end Formalism.MainNotions.AlgebraicJets
