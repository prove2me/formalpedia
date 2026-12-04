-- Prove2me | solution 1 for GlobalTheory.RowVand.v_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:43:35.513566+00:00
-- url     : https://prove2.me/submissions/95b65eb2-453b-4dfb-8a3b-357e8f0d0538

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset
namespace GlobalTheory.RowVand
theorem _root_.solution (c : Sz.Cfg) (hc : c.Ok) (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ c.k) :
    0 ≤ c.v i ∧ c.v i ≤ c.v 1 := by
  have hi : (i : ℝ) + 1 ≤ c.k := by exact_mod_cast h2
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have hD := hc.hDel
  have hv := hc.hv0
  unfold Sz.Cfg.v
  constructor
  · nlinarith
  · push_cast; nlinarith
end GlobalTheory.RowVand
