-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:42.119813+00:00
-- url     : https://prove2.me/submissions/6cb8d562-d71e-4c9a-90dc-e39f5b98c682

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow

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
theorem _root_.solution {K W : Type} [Field K] [AddCommGroup W] [Module K W] {v : K} (hv : v ≠ 0)
    (u b c : K) (n t : W) :
    v⁻¹ • ((u * (1 - b * v + c * v ^ 2)) • (n + v • t) - u • n) =
      u • (t - b • n + v • (c • (n + v • t) - b • t)) := by
  match_scalars <;> field_simp <;> ring
end GlobalTheory.PhiGam.Window
