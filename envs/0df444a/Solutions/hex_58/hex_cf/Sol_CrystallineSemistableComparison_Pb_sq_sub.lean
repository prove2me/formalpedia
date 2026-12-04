-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:00:58.288044+00:00
-- url     : https://prove2.me/submissions/9df7da04-ac5f-4512-b1af-80dae55d9bbd

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_5b.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingShortExactStatement
import Definitions.hex_48.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrameStatement
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R} (a b : IdF A) (T : C)
    (h : a.S T ≤ b.S T) : Subsingleton ((sq a b).obj T) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have h0 : ∀ z ∈ sqM a b T, z = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h hw)
  exact Subtype.ext ((h0 x hx).trans (h0 y hy).symm)
end CrystallineSemistableComparison.Pb
