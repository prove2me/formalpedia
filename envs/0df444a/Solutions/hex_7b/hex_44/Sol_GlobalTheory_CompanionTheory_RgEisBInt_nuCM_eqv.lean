-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisBInt.nuCM_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:11.231981+00:00
-- url     : https://prove2.me/submissions/e8d30338-ad5b-4d7c-9776-7a852268c9af

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_4f.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdeleMapMemIntAdIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing TensorProduct
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisBInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.RgEisBInt
theorem _root_.solution (x : 𝔸[F]) : eqv F E (nuCM F E x) = adeleMap F E x := by
  have h := (GroundTheory.BlockD.ThmBHecke.adeleEquiv F E).commutes x
  exact h
end GlobalTheory.CompanionTheory.RgEisBInt
