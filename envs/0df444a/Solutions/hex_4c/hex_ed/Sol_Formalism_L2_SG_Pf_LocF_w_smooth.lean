-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocF.w_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:25:11.076471+00:00
-- url     : https://prove2.me/submissions/5c1bddd7-5f7d-4e31-bdc3-f5b58c382e6a

import Mathlib
import Definitions.hex_92.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocScalarPf
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Theorems.hex_08.hex_10.Thm_Formalism_L2_SG_BesselSplit_smooth_translate_ds
import Theorems.hex_58.hex_7b.Thm_Formalism_L2_SG_Pf_WuBL_sigB_rep
import Theorems.hex_eb.hex_ff.Thm_Formalism_L2_SG_Pf_WuDec_lowSmoothSK
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_a8.hex_8c.Thm_WlocSk_UnitaryGroupBasics_isUnit_of_uh
import Theorems.hex_f6.hex_b7.Thm_WlocSk_UnitaryGroupBasics_uh_inv
import Theorems.hex_33.hex_81.Thm_WlocSk_UnitaryRepLocal_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped InnerProductSpace ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocF
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.LocF
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) :
    X.B.w (vOf X τ) ∈ smoothVecs (k := D.R.k) (r := D.R.rS) (sigB X (C.Q τ) (C.Qi τ) τ) := by
  have hds := Formalism.L2.SG.Pf.dsTr C τ
  obtain ⟨hrep, hiso⟩ := Formalism.L2.SG.Pf.WuBL.sigB_rep C τ
  obtain ⟨P, hP, hmem⟩ := C.y_low τ
  have hy := C.y_mem τ
  have hw1 : ‖X.B.w (vOf X τ)‖ = 1 := (X.low (vOf X τ)).1
  have hlow : IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamD D τ) (sigB X (C.Q τ) (C.Qi τ) τ)
      (sigB X (C.Q τ) (C.Qi τ) τ (C.y τ) (X.B.w (vOf X τ))) := ⟨P, hP, by rw [hiso _ hy, hw1], hmem⟩
  have hv0 := Formalism.L2.SG.Pf.WuDec.lowSmoothSK hds hlow
  have hyi : (C.y τ)⁻¹ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) := WlocSk.HM.uh_inv hy
  have hsm := Formalism.L2.SG.BesselSplit.smooth_translate_ds hds hv0 hyi
  have hinvy : (C.y τ)⁻¹ * C.y τ = 1 := Matrix.nonsing_inv_mul _ (WlocSk.HM.isUnit_of_uh hy)
  have e : sigB X (C.Q τ) (C.Qi τ) τ (C.y τ)⁻¹ (sigB X (C.Q τ) (C.Qi τ) τ (C.y τ) (X.B.w (vOf X τ))) =
      X.B.w (vOf X τ) := by
    rw [← ContinuousLinearMap.comp_apply, ← hrep.2 _ hyi _ hy, hinvy, hrep.1]
    rfl
  rw [e] at hsm
  exact hsm
end Formalism.L2.SG.Pf.LocF
