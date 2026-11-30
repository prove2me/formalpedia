-- Prove2me | solution 1 for GlobalTheory.LKTorus.sigR_mem_RInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:33.489579+00:00
-- url     : https://prove2.me/submissions/57bba234-cf66-4b20-bc56-c60c20db292a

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
theorem _root_.solution (c : L →ₐ[ℚ] L) {y : AfE ℚ L} (hy : y ∈ RInt ℚ L) :
    sigR c (FiniteAdeleRing (𝓞 ℚ) ℚ) y ∈ RInt ℚ L := by
  have hle : RInt ℚ L ≤ (RInt ℚ L).comap (sigR c (FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
    refine (Subring.closure_le).2 ?_
    rintro g (⟨⟨e, ⟨b, rfl⟩⟩, rfl⟩ | ⟨d, rfl⟩)
    · refine Subring.subset_closure (Or.inl ⟨⟨c (algebraMap (𝓞 L) L b), ⟨RingOfIntegers.mapRingHom (c : L →+* L) b, ?_⟩⟩, ?_⟩)
      · rfl
      · simp [sigR]
    · refine Subring.subset_closure (Or.inr ⟨d, ?_⟩)
      simp [sigR]
  exact hle hy
end GlobalTheory.LKTorus
