-- Prove2me | solution 1 for GlobalTheory.SplitCentral.exists_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:44:10.09744+00:00
-- url     : https://prove2.me/submissions/31517e95-8ffe-476b-8922-e839417a31a3

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral
namespace GlobalTheory.SplitCentral
theorem _root_.solution {D : D7} (V : HSp D) (u : Formalism.L2.Theta.AE D) (hu : u * cA D u = 1) :
    ∃ ζ : GA D V, Formalism.L2.Theta.mt V ζ =
      u • (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Theta.AE D)) :=
  exists_scalar (cA D) (JR (AF D.host.F) V.gram) u hu
end GlobalTheory.SplitCentral
