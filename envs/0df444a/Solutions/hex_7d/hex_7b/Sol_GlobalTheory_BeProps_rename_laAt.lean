-- Prove2me | solution 1 for GlobalTheory.BeProps.rename_laAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:30.639043+00:00
-- url     : https://prove2.me/submissions/ca2c40eb-a8be-49e9-93d8-86a54bbc0dda

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Definitions.hex_e7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConstantCoeffJetLogG
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_BiextInhab_bridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.BeProps
open MvPowerSeries GlobalTheory.ThStr Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BeProps
theorem _root_.solution (c : Bool) (s : ZMod d) :
    rename (sideEmb d) (laAt (l := l) (fun r => (c, r)) s) = jetLogG l d (s, if c then (1 : Fin 2) else 0) := by
  have h1 : HasSubst (fun r : ZMod d => (X (c, r) : MvPowerSeries (Bool × ZMod d) ℂ_[l])) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have h2 : HasSubst (X ∘ sideEmb d : Bool × ZMod d → MvPowerSeries (ZMod d × Fin 2) ℂ_[l]) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [← GlobalTheory.BiextInhab.bridge l d _ s, rename_eq_subst, laAt, laAt, subst_comp_subst_apply h1 h2]
  congr 1
  funext r
  rw [subst_X h2]
  rfl
end GlobalTheory.BeProps
