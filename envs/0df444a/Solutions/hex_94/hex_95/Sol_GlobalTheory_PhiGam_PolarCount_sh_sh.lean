-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.sh_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:21.963293+00:00
-- url     : https://prove2.me/submissions/f775be27-e99c-4586-bd2d-d663f354a7ac

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank
import Theorems.hex_05.hex_9c.Thm_GlobalTheory_PhiGam_PolarCount_vv_ne
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_PhiGam_PolarCount_mem_sh
import Theorems.hex_83.hex_80.Thm_GlobalTheory_PhiGam_PolarCount_smul_mem_sh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution (a b : ℤ) (N : Submodule k⟦X⟧ V) : sh b (sh a N) = sh (a + b) N := by
  ext x
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_sh.1 h
    exact smul_mem_sh b hy
  · intro h
    refine mem_sh.2 ⟨vv k ^ (-b) • x, ?_, ?_⟩
    · simpa using smul_mem_sh (-b) h
    · rw [smul_smul, ← zpow_add₀ vv_ne]; simp
end GlobalTheory.PhiGam.PolarCount
