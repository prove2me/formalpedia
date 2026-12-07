-- Prove2me | solution 2 for Formalism.DworkPowerSeriesWeights.jetPair_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:08:01.281764+00:00
-- url     : https://prove2.me/submissions/9cb33b84-79c1-4f98-89d4-e020d483c25e

import Definitions.hex_67.hex_f2.Def_Formalism_GaussJetBounds_StatementJ
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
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
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
variable {K : Type u} [Field K] {ι : Type}
theorem solution (F : MvPowerSeries ι K) : jetPair (0 : MvPolynomial ι K) F = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
