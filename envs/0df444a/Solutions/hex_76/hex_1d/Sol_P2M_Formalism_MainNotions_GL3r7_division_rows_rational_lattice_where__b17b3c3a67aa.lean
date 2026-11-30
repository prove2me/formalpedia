-- Prove2me | solution 1 for P2M_Formalism_MainNotions_GL3r7_division_rows_rational_lattice_where__b17b3c3a67aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:08.33264+00:00
-- url     : https://prove2.me/submissions/642e6d9e-3170-468b-a206-bd7db95fffbf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_aa.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FormalGroupJets
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_04.hex_17.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementFamilyConstant
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Theorems.hex_3c.hex_c4.Thm_Formalism_MainNotions_GL3r7_StatementThetaAB_to
import Theorems.hex_34.hex_14.Thm_Formalism_MainNotions_GL3r7_transInv7_to
import Theorems.hex_b2.hex_05.Thm_Formalism_MainNotions_GL3r7_gal1v7_to
import Theorems.hex_0f.hex_c1.Thm_Formalism_MainNotions_GL3r7_odd4v7_to
import Theorems.hex_9b.hex_a1.Thm_Formalism_MainNotions_GL3r7_odd7_to
import Theorems.hex_d9.hex_14.Thm_Formalism_MainNotions_GL3r7_OddThetaSeventhForm_to
import Theorems.hex_88.hex_57.Thm_Formalism_MainNotions_GL3r7_StatementThetaABFamily_to
import Theorems.hex_7f.hex_d1.Thm_Formalism_MainNotions_GL3r7_TwistedThetaSeventhForm_toEd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3r7
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3r7
namespace division_rows_rational_lattice
theorem _root_.solution {D : D7} (h : division_rows_rational_lattice D) :
    StandardLatticesGL3.transInv D ∧ StandardLatticesGL3.gal1 D ∧ StandardLatticesGL3.odd4 D ∧ StandardLatticesGL3.odd D ∧ TwistedThetaFamilies.TwistedThetaFamily D (1 / 2) :=
  ⟨h.2.1.to, h.2.2.1.to, h.2.2.2.1.to, h.2.2.2.2.1.to, h.2.2.2.2.2.toEd⟩
end division_rows_rational_lattice
end Formalism.MainNotions.GL3r7
