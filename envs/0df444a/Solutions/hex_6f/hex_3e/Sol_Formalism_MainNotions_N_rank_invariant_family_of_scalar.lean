-- Prove2me | solution 1 for Formalism.MainNotions.N.rank_invariant_family_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:56.148294+00:00
-- url     : https://prove2.me/submissions/295288e2-53bd-4a07-b105-a8967cd2f110

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_c8.hex_b7.Thm_Formalism_MainNotions_N_rank_invariant_of_nonzero_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
namespace Formalism.MainNotions.N
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h0 : ThetaScalarReferenceFamily Fm) (hI : IsotF Fm) (hR : MjRankF Fm) :
    SmallLevelRankEq Fm := by
  obtain ⟨x1, h1⟩ := h0
  obtain ⟨x2, h2⟩ := hI
  obtain ⟨x3, h3⟩ := hR
  refine ⟨max x1 (max x2 x3), fun x hx i => ?_⟩
  have hx23 := le_of_max_le_right hx
  exact rank_invariant_of_nonzero_scalar (Fm.L x i) (Fm.X x i) (h2 x (le_of_max_le_left hx23) i)
    (h3 x (le_of_max_le_right hx23) i) (h1 x (le_of_max_le_left hx) i)
end Formalism.MainNotions.N
