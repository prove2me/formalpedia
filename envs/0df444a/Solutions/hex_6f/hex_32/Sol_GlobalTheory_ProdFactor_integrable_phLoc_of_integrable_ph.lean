-- Prove2me | solution 1 for GlobalTheory.ProdFactor.integrable_phLoc_of_integrable_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:42.003238+00:00
-- url     : https://prove2.me/submissions/0b9b7a7b-21ec-4c36-9ac4-7de039e8ce6a

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_4a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableOfIntegrableProdOfContinuous
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhLocOfIntegrablePh
import Theorems.hex_d0.hex_e4.Thm_GlobalTheory_ProdFactor_fdegOf_pos
import Theorems.hex_1d.hex_4a.Thm_P2M_GlobalTheory_ProdFactor_integrable_factor__96c4b82eaf58


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.ProdFactor
namespace GlobalTheory.ProdFactor
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D), Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) → ∀ v, Integrable (Formalism.L2.SG.ProjRows.phLoc (ε := X.B.I.ε v) (X.B.σ v) (X.B.w v) (fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v))) (Formalism.REAL.muG (X.B.I.ε v)) := by
  intro D X hX v
  have hU : ∀ v, IsURepOn (UJset (X.B.I.ε v)) (X.B.σ v) := fun v => (X.ds v).2.2.1
  have hw : ∀ v, ‖X.B.w v‖ = 1 := fun v => (X.low v).1
  have hd : ∀ v, X.dv v ≠ 0 := fun v =>
    (fdegOf_pos (hU v) (X.ds v).2.2.2.2.1 (hw v)).ne'

  exact integrable_factor' X.B.I.ε X.B.σ X.B.w X.dv hU hw hd hX v
end GlobalTheory.ProdFactor
