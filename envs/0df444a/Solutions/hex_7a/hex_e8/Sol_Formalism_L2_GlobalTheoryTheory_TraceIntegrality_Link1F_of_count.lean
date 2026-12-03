-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link1F_of_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:58.069039+00:00
-- url     : https://prove2.me/submissions/aae70524-daaf-42cf-9327-1e86be73b736

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Theorems.hex_6e.hex_7a.Thm_Formalism_MainNotions_flipTwoThree_familyMass_of_massCount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution
    (h : ∀ (eps : ℝ) (Fm : Formalism.MainNotions.FamP eps), (∀ (x : ℝ) (i : Fm.Ix x), Formalism.L2.Herm.FullTied (Fm.D x i)) →
      Transference → ∃ C₀ : ℝ, 2 ≤ C₀ ∧ Formalism.MainNotions.flipTwoThree.MsCountF Fm C₀) : Link1F := by
  intro eps Fm hH hT
  obtain ⟨C₀, hC, hM⟩ := h eps Fm hH hT
  exact Formalism.MainNotions.flipTwoThree.familyMass_of_massCount Fm C₀ hC hM
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
