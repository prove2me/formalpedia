-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.large_parameter_facts_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:31.975561+00:00
-- url     : https://prove2.me/submissions/d3be881d-256b-4ada-bc95-49f51996d0b8

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem solution {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A) (hB : Big P.L P.x X' A) :
    ParameterBounds P X' A := by
  have hX1 := hB.X1
  have hL := hB.L_ge
  have htA := hR.t_le
  have h1 := hH.t_ge
  have h2 := hR.f_le
  have h3 := hR.f_eq
  have h4 := hH.Nr_eq
  have h5 := hH.m_pos
  have hnt : P.n ≤ P.t := by omega
  have hkt : P.k ≤ P.t := by omega
  have hft : P.f ≤ P.t := by omega
  have ht1 : 1 ≤ P.t := by omega
  have hNr : P.Nr ≤ 2 * P.t := by omega
  have hnt' : (P.n : ℝ) ≤ P.t := by exact_mod_cast hnt
  have hkt' : (P.k : ℝ) ≤ P.t := by exact_mod_cast hkt
  have hft' : (P.f : ℝ) ≤ P.t := by exact_mod_cast hft
  have ht1' : (1 : ℝ) ≤ P.t := by exact_mod_cast ht1
  have hNr' : (P.Nr : ℝ) ≤ 2 * P.t := by exact_mod_cast hNr
  exact ⟨Real.exp_pos _, by linarith, by linarith, hB.x_ge, hB.L_ge,
    by exact_mod_cast hH.n_pos, by exact_mod_cast hR.m_ge, by linarith, by linarith,
    by linarith, htA, ht1', hNr', by exact_mod_cast h3, hR.S_ge, hH.t_le⟩
