-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.locTied6_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:59:48.270183+00:00
-- url     : https://prove2.me/submissions/eeddfedd-a1f6-4692-a410-7f90587b933f

import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution (hC : Cmp l) (P : LocPrime l) (AI : LocAinf l P) :
    Nonempty (LocTied l P AI) → Nonempty (LocTied6 l P AI) := by
  rintro ⟨T⟩
  obtain ⟨eB, eD, eP, h⟩ := hC
  exact ⟨toCompanionTheory h T⟩
end Formalism.BasicNotions.CmpTie
