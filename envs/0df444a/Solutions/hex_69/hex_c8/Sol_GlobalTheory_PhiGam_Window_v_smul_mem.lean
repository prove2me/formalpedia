-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.v_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:05.262631+00:00
-- url     : https://prove2.me/submissions/b2995a3c-1429-4275-91b7-dfb2406b0d42

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_PhiGam_Window_vv_coe
import Theorems.hex_4a.hex_9f.Thm_GlobalTheory_PhiGam_Window_coe_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {N : Submodule k⟦X⟧ V} {n : V} (hn : n ∈ N) : vv k • n ∈ N := by
  rw [vv_coe, coe_smul_eq]; exact N.smul_mem _ hn
end GlobalTheory.PhiGam.Window
