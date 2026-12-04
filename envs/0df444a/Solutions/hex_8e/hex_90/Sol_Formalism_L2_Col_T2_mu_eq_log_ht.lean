-- Prove2me | solution 1 for Formalism.L2.Col.T2.mu_eq_log_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:04:15.526541+00:00
-- url     : https://prove2.me/submissions/9f7b7482-d664-4f03-8c3f-5b49ce1e8db4

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu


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
open Formalism.L2.Col.T2
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
namespace Formalism.L2.Col.T2
theorem _root_.solution {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (L : Submodule (𝓞 K) V) (hL : L.FG) (h0 : L ≠ ⊥) :
    muDef b X L = -Real.log (ht b X L) / ((nPl K : ℝ) * (rkK L : ℝ)) := by
  have h1 := (sizeMu K V ι b X hX L hL h0).2.1
  have h2 := (plLat K V ι b X hX L hL).2.2
  rw [h1]
  unfold size
  rw [Real.log_rpow h2]
  ring
end Formalism.L2.Col.T2
