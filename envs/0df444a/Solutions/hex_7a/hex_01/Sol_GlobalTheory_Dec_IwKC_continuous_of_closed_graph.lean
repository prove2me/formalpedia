-- Prove2me | solution 1 for GlobalTheory.Dec.IwKC.continuous_of_closed_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:51.543244+00:00
-- url     : https://prove2.me/submissions/6cc9a530-eac2-4bcf-ae8a-f94c7f734d6a

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.IwKC
variable {n : ℕ}
namespace GlobalTheory.Dec.IwKC
theorem _root_.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y} (h : IsClosed {p : X × Y | p.2 = f p.1}) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun C hC => ?_
  have e : f ⁻¹' C = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
      show f p.1 ∈ C
      rw [← (show p.2 = f p.1 from hp)]
      exact hpC
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd))
end GlobalTheory.Dec.IwKC
