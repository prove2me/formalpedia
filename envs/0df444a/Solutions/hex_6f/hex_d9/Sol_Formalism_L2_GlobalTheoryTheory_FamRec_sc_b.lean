-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.sc_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:15.029133+00:00
-- url     : https://prove2.me/submissions/74efb8f5-6ffc-412d-9192-c5e5a9b238d2

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_b9.hex_bc.Thm_Formalism_MainNotions_Lnk_Mod_s_eps
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
include hx
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : (Fm.L x M.i0).sc.b = bTx x eps := by
  show Real.exp ((Fm.L x M.i0).sc.x ^ (Fm.L x M.i0).sc.eps) = _
  rw [M.s_x hx, M.s_eps]; rfl
end Formalism.L2.GlobalTheoryTheory.FamRec
