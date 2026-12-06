-- Prove2me | solution 2 for GlobalTheory.T.transport_real_points_bijective_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:52.235431+00:00
-- url     : https://prove2.me/submissions/56b0722c-a791-4a05-bf6a-d1c7f096fbcd

import Mathlib
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRealPointsBijectiveMultiplicative
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRealPointsBijectiveMultiplicativeStatement
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CovDom_transport_real_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (θ : ℝ) (C : Choice X θ), (∀ x : InfinitePlace D.host.E → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS, (∀ w, Matrix.of (x w) ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS) → ∃ g : X.B.I.Ginf, Gm D (trX X C g) = x) ∧ Function.Injective (fun g : X.B.I.Ginf => Gm D (trX X C g)) ∧ ∀ (s g : X.B.I.Ginf) (w : InfinitePlace D.host.E), Matrix.of (Gm D (trX X C (s * g)) w) = Matrix.of (Gm D (trX X C s) w) * Matrix.of (Gm D (trX X C g) w) := by
  first | exact @GlobalTheory.CovDom.transport_real_points | exact GlobalTheory.CovDom.transport_real_points | (intros; apply GlobalTheory.CovDom.transport_real_points <;> assumption)
end _root_.GlobalTheory.T
