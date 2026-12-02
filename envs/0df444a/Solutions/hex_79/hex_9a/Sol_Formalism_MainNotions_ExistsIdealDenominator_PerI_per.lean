-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.PerI.per
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:26:32.751161+00:00
-- url     : https://prove2.me/submissions/61944a5c-617a-44a2-bb83-6c65704ac8b4

import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
variable {E L V : Type} [Field E] [NumberField E] [AddCommGroup L] [Module (𝓞 E) L]
theorem _root_.solution {I : Ideal (𝓞 E)} {φ : L → V} (h : PerI I φ) {N : ℕ} (hN : (N : 𝓞 E) ∈ I) : Per N φ  := by
  intro x z
  apply h
  have := Submodule.smul_mem_smul hN (Submodule.mem_top : z ∈ (⊤ : Submodule (𝓞 E) L))
  first
    | (simpa [Nat.cast_smul_eq_nsmul] using this)
    | (convert this using 1; simp [Nat.cast_smul_eq_nsmul])
    | (convert this using 1; simp)

