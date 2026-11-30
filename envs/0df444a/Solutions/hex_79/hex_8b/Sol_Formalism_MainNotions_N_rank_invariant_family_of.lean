-- Prove2me | solution 1 for Formalism.MainNotions.N.rank_invariant_family_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:40:30.044342+00:00
-- url     : https://prove2.me/submissions/7cbb8614-5f06-4bc0-a610-c9a9cbbf7f7a

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
import Theorems.hex_e3.hex_d3.Thm_Formalism_MainNotions_N_rank_invariant_of_constancy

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h32 : Formalism.MainNotions.SumRepresentations.ConclusionF1 Fm) (hI : IsotF Fm) (hR : MjRankF Fm)
    (hne : LocNeF Fm) (h3 : Adm3F Fm) : SmallLevelRankEq Fm := by
  obtain ⟨x1, h1⟩ := h32
  obtain ⟨x2, h2⟩ := hI
  obtain ⟨x3, h3'⟩ := hR
  obtain ⟨x4, h4⟩ := hne
  obtain ⟨x5, h5⟩ := h3
  refine ⟨max (max x1 x2) (max x3 (max x4 x5)), fun x hx i => ?_⟩
  have ha := le_of_max_le_left hx
  have hb := le_of_max_le_right hx
  have hc := le_of_max_le_right hb
  have hp := h1 x (le_of_max_le_left ha) i
  have h42 : SumRepresentations.Conclusion42 (Fm.D x i) := by
    first
      | exact hp.1
      | exact hp.2
      | exact hp.2.1
      | exact hp.2.2
      | exact hp.2.2.1
      | exact hp.1.2
      | (unfold SumRepresentations.Conclusion1 at hp; first | exact hp.1 | exact hp.2 | exact hp.2.1 | exact hp.2.2 | exact hp.2.2.1 | exact hp.2.2.2)
      | (unfold SumRepresentations.Conclusion1 at hp; exact hp)
  exact rank_invariant_of_constancy (Fm.L x i) (Fm.X x i) h42 (h2 x (le_of_max_le_right ha) i)
    (h3' x (le_of_max_le_left hb) i) (h4 x (le_of_max_le_left hc) i) (h5 x (le_of_max_le_right hc) i)
end Formalism.MainNotions.N
