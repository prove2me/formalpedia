-- Prove2me | solution 1 for PI.LocMassTypM.continuous_locF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:36.378497+00:00
-- url     : https://prove2.me/submissions/1b739fc5-4524-42c2-a45c-717cd3f246b2

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution {r : ℕ} (a : Fin (r + 1)) :
    Continuous (fun X : TupV (E := E) v n (r + 1) => locF v X a) := by
  unfold locF
  exact (continuous_const : Continuous fun _ : TupV (E := E) v n (r + 1) => sc (E := E) v (alp v r a)).smul
    (continuous_apply a : Continuous fun X : TupV (E := E) v n (r + 1) => X a)
end PI.LocMassTypM
