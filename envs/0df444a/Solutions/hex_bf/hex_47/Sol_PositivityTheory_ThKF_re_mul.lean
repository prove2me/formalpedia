-- Prove2me | solution 1 for PositivityTheory.ThKF.re_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:36:36.132938+00:00
-- url     : https://prove2.me/submissions/d6e5c0ab-f7cb-4fd3-9e18-6426007b0939

import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF
theorem _root_.solution {m : ℕ} {Y : Spc F E m} {R : Type} [Zero R] {ev : AF F → R} {g k : UA σ Y.J} (hg : g ∈ UAt σ Y ev)
    (hk : k ∈ UAt σ Y ev) : g * k ∈ UAt σ Y ev := fun u hu => by
  have e : mat (g * k) - 1 = mat g * (mat k - 1) + (mat g - 1) := by
    rw [show mat (g * k) = mat g * mat k from rfl, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [e, smul_add, hg u hu, ← Matrix.mul_smul, hk u hu, Matrix.mul_zero, add_zero]
end PositivityTheory.ThKF
