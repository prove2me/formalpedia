-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.diffstep.exp_div_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:17.781897+00:00
-- url     : https://prove2.me/submissions/3774bbf7-2e8f-4afb-b167-6fca00e25124

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_b1.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
import Definitions.hex_8c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExpDivExpEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.diffstep
namespace PositivityTheory.Rg.Rs.diffstep
theorem _root_.solution {n r : ℕ} (hr : 0 < r) (hrn : r < n) (x : Fin n → ℝ) :
    Real.exp (x ⟨r, hrn⟩) / Real.exp (x ⟨r - 1, by omega⟩) = Real.exp (-An.sr x r) := by
  rw [An.sr, dif_pos ⟨hr, hrn⟩, ← Real.exp_sub]
  congr 1
  ring
end PositivityTheory.Rg.Rs.diffstep
