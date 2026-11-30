-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.kval_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:02.848227+00:00
-- url     : https://prove2.me/submissions/1da4d658-73fd-4059-b7f0-9f586027d4e0

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
theorem _root_.solution {N0 N1 l : ℕ} [Fact l.Prime] {Lt : Type} [Fintype Lt] [DecidableEq Lt] {nu : Lt → YoungDiagram}
    {Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]} {B B' : ℝ} (h : product_zeroth_first_parts.KvalGe N0 N1 l nu Th B) (hB : B' ≤ B) :
    product_zeroth_first_parts.KvalGe N0 N1 l nu Th B' := by
  unfold product_zeroth_first_parts.KvalGe at h ⊢
  intro I m
  refine (h I m).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fact.out : Nat.Prime l).one_lt.le
  · linarith
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
