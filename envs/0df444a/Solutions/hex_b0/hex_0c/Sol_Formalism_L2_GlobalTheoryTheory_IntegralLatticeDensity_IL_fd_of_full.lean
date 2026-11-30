-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.fd_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:23:52.087048+00:00
-- url     : https://prove2.me/submissions/10e1f802-77b7-44a6-be29-2b826ed0ce4f

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution {M : AddSubgroup (VC D N N')} (hM : FullLat M) :
    ∃ t : Set (VC D N N'), IsAddFundamentalDomain M t volume := by
  obtain ⟨hd, hs⟩ := hM
  let L : Submodule ℤ (VC D N N') := M.toIntSubmodule
  have : DiscreteTopology L := hd
  have : IsZLattice ℝ L := ⟨hs⟩
  exact ⟨_, ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
