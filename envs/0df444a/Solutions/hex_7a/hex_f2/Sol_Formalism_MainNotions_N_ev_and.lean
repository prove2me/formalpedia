-- Prove2me | solution 1 for Formalism.MainNotions.N.ev_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:41:01.13016+00:00
-- url     : https://prove2.me/submissions/d86b1340-0129-41b3-991d-366446957880

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {P Q : ∀ x, Fm.Ix x → Prop}
    (hP : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, P x i) (hQ : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Q x i) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, P x i ∧ Q x i := by
  obtain ⟨x1, h1⟩ := hP
  obtain ⟨x2, h2⟩ := hQ
  exact ⟨max x1 x2, fun x hx i =>
    ⟨h1 x (le_trans (le_max_left _ _) hx) i, h2 x (le_trans (le_max_right _ _) hx) i⟩⟩
end Formalism.MainNotions.N
