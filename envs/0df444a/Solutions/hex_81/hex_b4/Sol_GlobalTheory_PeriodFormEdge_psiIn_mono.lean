-- Prove2me | solution 1 for GlobalTheory.PeriodFormEdge.psiIn_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:33.468709+00:00
-- url     : https://prove2.me/submissions/27f0a18c-3b6b-49ff-8cda-743d1fca557b

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodFormEdge
open ReciprocityTheory.ChartRestriction.G.Out Formalism.L2.Pj IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
namespace GlobalTheory.PeriodFormEdge
theorem _root_.solution (D : DegPre R) (χ : D.X) {I J : Ideal R} (hIJ : I ≤ J) (h : D.PsiIn χ I) : D.PsiIn χ J := by
  intro j V hV hle hh
  obtain ⟨r, hr, e⟩ := h j V hV hle hh
  exact ⟨r, Ideal.map_mono hIJ hr, e⟩
end GlobalTheory.PeriodFormEdge
