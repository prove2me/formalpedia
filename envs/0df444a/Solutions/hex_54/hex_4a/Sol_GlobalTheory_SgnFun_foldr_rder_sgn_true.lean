-- Prove2me | solution 1 for GlobalTheory.SgnFun.foldr_rder_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:52:47.727938+00:00
-- url     : https://prove2.me/submissions/a6a8a3b2-a2f1-449a-a962-d8221c8e6d15

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_b2.hex_fe.Thm_GlobalTheory_SgnFun_rder_sgn_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}
namespace GlobalTheory.SgnFun
theorem _root_.solution (hL : SgnLaw θ true V) :
    ∀ (l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ)) (f : GA D V → ℂ),
      l.foldr (fun p F => Rder θ (sgn true V) p.1 p.2 F) (fun g => f (ofSgn true V g)) =
        fun g => l.foldr (fun p F => Rder θ V p.1 p.2 F) f (ofSgn true V g)
  | [], _ => rfl
  | p :: l, f => by
    rw [List.foldr_cons, List.foldr_cons, solution hL l f, rder_sgn_true hL]
end GlobalTheory.SgnFun
