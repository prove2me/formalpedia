-- Prove2me | solution 1 for GlobalTheory.blockFieldPairProjections.one_tmul_single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:42.843763+00:00
-- url     : https://prove2.me/submissions/d6630898-c156-41d3-915e-6352f37e2593

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.blockFieldPairProjections
theorem _root_.solution {v : HeightOneSpectrum (𝓞 L⁺)} {a : v.adicCompletion L⁺}
    (ha : a ∈ v.adicCompletionIntegers L⁺) : (1 : L) ⊗ₜ[L⁺] single v a ∈ ALint L := by
  refine Subring.subset_closure (Or.inr ⟨_, fun u => ?_, rfl⟩)
  by_cases hu : u = v
  · subst hu; rwa [single_self]
  · rw [single_ne hu]; exact zero_mem _
end GlobalTheory.blockFieldPairProjections
