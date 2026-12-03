-- Prove2me | solution 1 for Formalism.L2.Col.ne_conjPrime_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:09:59.372333+00:00
-- url     : https://prove2.me/submissions/4a36f51b-1ebf-4a31-b794-5936a2be465d

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (h : Q ≠ conjPrime₂ P) : P ≠ conjPrime₂ Q := fun e =>
  h (by rw [e, conjugatePrime_conjugatePrime])
end Formalism.L2.Col
