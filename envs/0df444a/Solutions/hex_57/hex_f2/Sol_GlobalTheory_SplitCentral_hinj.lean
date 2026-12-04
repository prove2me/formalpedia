-- Prove2me | solution 1 for GlobalTheory.SplitCentral.hinj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:56:19.90882+00:00
-- url     : https://prove2.me/submissions/4d9c71fa-e62b-443f-9379-66009ac2afe9

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar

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
theorem _root_.solution {D : D7} {V : HSp D} (g h : GA D V) (hh : Formalism.L2.Theta.mt V g = Formalism.L2.Theta.mt V h) :
    g = h := Subtype.ext (Units.ext hh)
end GlobalTheory.SplitCentral
