-- Prove2me | solution 2 for GlobalTheory.PhiGam.mem_sh_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:59.663102+00:00
-- url     : https://prove2.me/submissions/e0dab987-bf7d-473f-96b0-e2bd2bc955f1

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V]
variable [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]
theorem solution {a : ℤ} {N : Submodule k⟦X⟧ V} {x : V} :
    x ∈ sh a N ↔ ∃ y ∈ N, vv k ^ a • y = x := by 
  exact Iff.rfl
