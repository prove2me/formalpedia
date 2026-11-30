-- Prove2me | solution 1 for GlobalTheory.LKTorus.idF_mem_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:57.516959+00:00
-- url     : https://prove2.me/submissions/4aa5602e-46f6-43f2-9e8e-0a726870c82d

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]
namespace GlobalTheory.LKTorus
theorem _root_.solution {u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (hu : (u : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ)
    (hu' : ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ intAd ℚ) : idF ℚ L u ∈ intU ℚ L := by
  rw [intU, Submonoid.mem_units_iff]
  refine ⟨Subring.subset_closure (Or.inr ⟨⟨_, hu⟩, rfl⟩), ?_⟩
  rw [← map_inv]
  exact Subring.subset_closure (Or.inr ⟨⟨_, hu'⟩, rfl⟩)
end GlobalTheory.LKTorus
