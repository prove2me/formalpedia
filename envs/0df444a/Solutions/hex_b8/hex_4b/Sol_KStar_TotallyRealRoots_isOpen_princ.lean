-- Prove2me | solution 1 for KStar.TotallyRealRoots.isOpen_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:26.484244+00:00
-- url     : https://prove2.me/submissions/87e9d71f-3ccc-4033-b879-ce44a74eeffc

import Definitions.hex_49.hex_e5.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_UnitsMapSurjOfZmod
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem mem_princ_iff_norm {a : ℕ} {u : ℤ_[l]ˣ} :
    u ∈ princ l a ↔ ‖(u : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-a : ℤ) := by
  rw [mem_princ, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution (a : ℕ) : IsOpen (princ l a : Set ℤ_[l]ˣ) := by
  have hr : ((l : ℝ) ^ (-a : ℤ)) ≠ 0 :=
    (zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _).ne'
  have hset : (princ l a : Set ℤ_[l]ˣ) =
      Units.val ⁻¹' Metric.closedBall (1 : ℤ_[l]) ((l : ℝ) ^ (-a : ℤ)) := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    exact mem_princ_iff_norm
  have hopen : IsOpen (princ l a : Set ℤ_[l]ˣ) := by
    rw [hset]
    exact Units.continuous_val.isOpen_preimage _ (IsUltrametricDist.isOpen_closedBall _ hr)
  exact hopen
end KStar.TotallyRealRoots
