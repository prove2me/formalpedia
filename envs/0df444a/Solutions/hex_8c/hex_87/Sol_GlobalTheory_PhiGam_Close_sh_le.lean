-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.sh_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:27.459043+00:00
-- url     : https://prove2.me/submissions/c03978bd-4981-4216-bbb1-be564cd9b36e

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Theorems.hex_b9.hex_51.Thm_GlobalTheory_PhiGam_mem_sh_iff_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
omit [Module k V]
namespace GlobalTheory.PhiGam.Close
namespace _root_.GlobalTheory.PhiGam.Close
theorem _root_.solution {a : ℕ} {N N' : Submodule k⟦X⟧ V}
    (h : ∀ x ∈ N, _root_.GlobalTheory.PhiGam.vv k ^ a • x ∈ N') :
    _root_.GlobalTheory.PhiGam.sh a N ≤ N' := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := _root_.GlobalTheory.PhiGam.mem_sh_iff_exists.mp hx
  simpa [zpow_natCast] using h y hy
end _root_.GlobalTheory.PhiGam.Close
end GlobalTheory.PhiGam.Close
