-- Prove2me | solution 1 for P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:33.24664+00:00
-- url     : https://prove2.me/submissions/4bacd1f6-5e12-4cae-8b40-5876ff9b87b2

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_15.hex_cc.Thm_Formalism_L2_Ker_ab_conj_conj
import Theorems.hex_28.hex_ef.Thm_Formalism_L2_Ker_ab_one_star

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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : OneAt (conjPrime₂ P) a) : OneAt P (star a) := by
  have := ab_one_star h
  rwa [ab_conj_conj] at this
end Formalism.L2.Ker
