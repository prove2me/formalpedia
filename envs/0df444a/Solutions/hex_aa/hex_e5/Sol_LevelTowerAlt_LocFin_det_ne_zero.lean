-- Prove2me | solution 1 for LevelTowerAlt.LocFin.det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:12.113569+00:00
-- url     : https://prove2.me/submissions/32894245-fbaf-4152-9db1-7b534a58c580

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
import Theorems.hex_77.hex_68.Thm_LevelTowerAlt_LocFin_repr_sum
import Theorems.hex_08.hex_15.Thm_LevelTowerAlt_LocFin_eq_of_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}
namespace LevelTowerAlt.LocFin
theorem _root_.solution (e : Module.Basis (Fin N) ℤ Λ) {v : Fin m → Λ} (hv : LinearIndependent ℤ v) :
    (coords e v * (coords e v)ᵀ).det ≠ 0 := by
  intro h
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : ((coords e v)ᵀ *ᵥ y) ⬝ᵥ ((coords e v)ᵀ *ᵥ y) = 0 := by
    have : ((coords e v)ᵀ *ᵥ y) ⬝ᵥ ((coords e v)ᵀ *ᵥ y) = y ⬝ᵥ ((coords e v * (coords e v)ᵀ) *ᵥ y) := by
      rw [← mulVec_mulVec, dotProduct_mulVec y, ← mulVec_transpose]
    rw [this, hy, dotProduct_zero]
  have h2 : (coords e v)ᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.1 h1
  have h3 : ∑ i, y i • v i = 0 := by
    apply eq_of_repr e
    rw [repr_sum, h2]
    funext k
    simp
  exact hy0 (funext (Fintype.linearIndependent_iff.1 hv y h3))
end LevelTowerAlt.LocFin
