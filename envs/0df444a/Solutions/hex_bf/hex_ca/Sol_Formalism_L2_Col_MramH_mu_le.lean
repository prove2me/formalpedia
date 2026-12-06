-- Prove2me | solution 1 for Formalism.L2.Col.MramH_mu_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:40:42.113031+00:00
-- url     : https://prove2.me/submissions/7275500d-ff07-42be-af14-562b993f5dc6

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_70.hex_87.Thm_Formalism_L2_Col_MramH_mu
import Theorems.hex_bb.hex_cc.Thm_Formalism_L2_Col_log_ratio_nonneg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
theorem solution (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (hT : 2 < Pr.T u) :
    (MramH W Ch hX u).mu ≤ (Mu0H W Ch hX u).mu := by
  rw [MramH_mu W Ch hX hPr hbig u hT]
  have h := log_ratio_nonneg hT
  have hf : (0 : ℝ) ≤ X.f := Nat.cast_nonneg _
  have : 0 ≤ (X.f : ℝ) * Real.log ((Pr.T u : ℝ) - 1) / ((Pr.T u : ℝ) - 2) := by
    rw [mul_div_assoc]
    exact mul_nonneg hf h
  linarith
