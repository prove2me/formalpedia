-- Prove2me | solution 1 for Formalism.L2.Col.InertOff.ne_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:06.768488+00:00
-- url     : https://prove2.me/submissions/e7c5f5f8-b2ba-4e12-b267-7da9df55fe25

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm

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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
namespace InertOff
theorem _root_.solution {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : InertOff S0) {R : HeightOneSpectrum (𝓞 E)}
    (h : R ∈ S0) : R ≠ P.1 := fun e => P.2.2.2 (e ▸ h)
end InertOff
end Formalism.L2.Col
