-- Prove2me | solution 1 for Formalism.L2.SG.EvalTRph.integral_ph_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:29:17.220665+00:00
-- url     : https://prove2.me/submissions/626d0591-fff5-4b1f-8e4e-6c4f91b46994

import Mathlib
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_e2.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTRph
import Theorems.hex_2b.hex_b4.Thm_Formalism_L2_SG_EvalTRph_isFdeg_dv
import Theorems.hex_46.hex_a8.Thm_Formalism_L2_SG_EvalTRph_inner_tens_orbit
import Theorems.hex_52.hex_2c.Thm_Formalism_L2_SG_EvalTRph_inner_tens_self
import Theorems.hex_f9.hex_e7.Thm_Formalism_L2_SG_Pf_glob_schur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.ProjRows
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTRph
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTRph
theorem _root_.solution
    (hL : ∀ v, Integrable (phLoc (ε := X.B.I.ε v) (X.B.σ v) (X.B.w v) (X.dv v)) (Formalism.REAL.muG (X.B.I.ε v))) :
    Integrable (fun g => X.ph g * mInf X.B.I X.B.σ X.B.w g) (muInf X.B.I) ∧
      ∫ g, X.ph g * mInf X.B.I X.B.σ X.B.w g ∂(muInf X.B.I) = 1 := by
  have hU : ∀ v, IsURepOn (UJset (X.B.I.ε v)) (X.B.σ v) := fun v => (X.ds v).2.2.1
  have hw : ∀ v, ‖X.B.w v‖ = 1 := fun v => (X.low v).1
  have hs := Formalism.L2.SG.Pf.glob_schur X.B.I X.B.σ X.dv X.B.w hU (isFdeg_dv X) hw hL X.B.σs X.B.tens
    X.B.tens_spec (X.B.tens X.B.w)
  simp_rw [inner_tens_orbit X] at hs
  rw [inner_tens_self X] at hs
  exact hs
end Formalism.L2.SG.EvalTRph
