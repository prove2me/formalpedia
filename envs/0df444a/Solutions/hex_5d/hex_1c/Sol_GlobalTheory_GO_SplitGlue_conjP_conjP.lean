-- Prove2me | solution 1 for GlobalTheory.GO.SplitGlue.conjP_conjP
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:37:03.461247+00:00
-- url     : https://prove2.me/submissions/515b5eae-9d93-405d-b94b-37cccc1e07c3

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.SplitGlue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
theorem solution (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by
  first
  | (apply IsDedekindDomain.HeightOneSpectrum.ext; ext x; simp [conjPrime₂, Ideal.mem_comap, cO_cO])
  | (ext x; simp [conjPrime₂, Ideal.mem_comap, cO_cO])
  | (rcases P with ⟨I, h1, h2⟩; simp only [conjPrime₂]; congr 1; ext x; simp [Ideal.mem_comap, cO_cO])
