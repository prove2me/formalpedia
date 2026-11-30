-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.SemiPt.span_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:57:22.920037+00:00
-- url     : https://prove2.me/submissions/a337b69f-8aa9-4745-a75e-7250af34ff31

import Definitions.hex_f0.hex_ee.Def_ReciprocityTheory_SemistableReduction_SemiDegG
import Definitions.hex_ba.hex_4a.Def_ReciprocityTheory_SemistableReduction_SemiDegT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder
namespace ReciprocityTheory.MultiplicativeHeights.SemiPt
theorem _root_.solution {K : Type} [Field K] [NumberField K] {r k : ℕ}
    (Q : Matrix (Fin r) (Fin r) K) (b : Fin k → Fin r → K) :
    Submodule.span (𝓞 K) (Set.range fun i => Q *ᵥ b i) =
      (Submodule.span (𝓞 K) (Set.range b)).map (matLin Q) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl
end ReciprocityTheory.MultiplicativeHeights.SemiPt
