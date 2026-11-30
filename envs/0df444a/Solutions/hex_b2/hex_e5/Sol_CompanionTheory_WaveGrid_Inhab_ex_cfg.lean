-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Inhab.ex_cfg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:11:20.908166+00:00
-- url     : https://prove2.me/submissions/94a225dd-e8cd-4ca3-b9a4-7685eb1d9636

import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_fd.hex_42.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CfgTie
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Theorems.hex_80.hex_f6.Thm_CompanionTheory_WaveGrid_Inhab_nq_of_lamData
import Theorems.hex_5a.hex_37.Thm_CompanionTheory_WaveGrid_Inhab_lamData_c
import Theorems.hex_77.hex_ef.Thm_CompanionTheory_WaveGrid_Inhab_Pc_OK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Inhab
open Formalism.FourierDecayAlt Finset CompanionTheory.WaveGrid GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid.Inhab
theorem _root_.solution : NQ Pc (PStar (fun s : Fin (2 * Pc.r + Pc.k + 1) => cfg₁.lam (s + 1)) 10) {-107, -112, -117}
    (nqΛ Pc 401) := by
  refine nq_of_lamData Pc Pc_OK 2 (by norm_num) (by show 2 ≤ 4; norm_num) (by show 2 ≤ 4; norm_num)
    cfg₁.lam 10 (4 * cfg₁.Del) 401 lamData_c _ ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  right
  rcases hy with rfl | rfl | rfl <;>
    simp [Pc, cfgPar, Sz.Cfg.u, Sz.Cfg.v, Sz.Cfg.ulast, cfg₁, cfg₀] <;> norm_num
end CompanionTheory.WaveGrid.Inhab
