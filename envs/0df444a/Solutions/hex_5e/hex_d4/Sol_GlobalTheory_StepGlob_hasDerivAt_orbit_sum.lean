-- Prove2me | solution 1 for GlobalTheory.StepGlob.hasDerivAt_orbit_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:42:03.475162+00:00
-- url     : https://prove2.me/submissions/38a152c3-72aa-4cea-a97e-e4e1be404f60

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_3d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMultilinearMapOfInnerProd
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormSqTensUpdate
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtOrbitTens
import Definitions.hex_15.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepSpacePropsOfDiff
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VPSubOfLocalBound
import Definitions.hex_00.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentiableAtOrbit
import Theorems.hex_ed.hex_9e.Thm_GlobalTheory_StepGlob_orbit_sum
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_TensDer_hasDerivAt_orbit_tens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace (stepSpace IsDiffVec IsONFamily stepConst)
noncomputable section
open GlobalTheory GlobalTheory.StepGlob
variable (B : RowsAut)
variable {B} (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v))
  (hd : ∀ v P, ∀ w ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P, IsDiffVec (B.I.ε v) (B.σ v) w)
include hU hd
open Classical
namespace GlobalTheory.StepGlob
theorem _root_.solution {P k : ℕ} (E : gInf B) (u : Fin k → ∀ v, B.H v)
    (hu : ∀ l v, u l v ∈ stepSpace (B.I.ε v) (B.lam v) (B.σ v) P) :
    HasDerivAt (orbit B E (∑ l, B.tens (u l)))
      (∑ l, ∑ v, B.tens (Function.update (u l) v
        (GlobalTheory.IndefiniteRowSideFullHecke.OrbitDifferenceSpace.dAct (B.σ v) (E v).1 (u l v)))) 0 := by
  rw [orbit_sum]
  refine HasDerivAt.fun_sum fun l _ => ?_
  exact GlobalTheory.TensDer.hasDerivAt_orbit_tens B E (u l) _
    (fun v => (hd v P _ (hu l v) _ (E v).2).hasDerivAt) (fun v => (hU v).1.1)
end GlobalTheory.StepGlob
