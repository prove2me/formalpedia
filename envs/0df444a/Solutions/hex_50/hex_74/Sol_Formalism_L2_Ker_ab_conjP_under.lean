-- Prove2me | solution 1 for Formalism.L2.Ker.ab_conjP_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:19.431487+00:00
-- url     : https://prove2.me/submissions/9b8f98cc-5d44-4144-b1ec-f1d84fd3513f

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_a7.hex_64.Thm_Formalism_L2_Ker_ab_cO_alg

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
variable (X : Fields)
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.Ok) (P : HeightOneSpectrum (𝓞 X.E)) : (conjPrime₂ P).asIdeal.under (𝓞 X.F) = P.asIdeal.under (𝓞 X.F) := by
  ext x
  rw [Ideal.mem_under, Ideal.mem_under, mem_conjP, ab_cO_alg X hX]
end Formalism.L2.Ker
