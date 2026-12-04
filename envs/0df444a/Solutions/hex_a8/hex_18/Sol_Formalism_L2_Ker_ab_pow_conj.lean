-- Prove2me | solution 1 for Formalism.L2.Ker.ab_pow_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:02:26.529282+00:00
-- url     : https://prove2.me/submissions/691f21af-941a-476d-be02-3f9fbc79c800

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (k : ℕ) {r : 𝓞 E} (h : r ∈ P.asIdeal ^ k) : cO E r ∈ (conjPrime₂ P).asIdeal ^ k := by
  have h1 : P.asIdeal.map (cO E) ≤ (conjPrime₂ P).asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mem_conjP, cO_cO]
    exact hp
  have h2 : cO E r ∈ (P.asIdeal ^ k).map (cO E) := Ideal.mem_map_of_mem _ h
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2
end Formalism.L2.Ker
