-- Prove2me | solution 1 for GlobalTheory.BK.HatInj.exists_lastMax_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:10:57.024337+00:00
-- url     : https://prove2.me/submissions/44e5eb88-c73e-439d-9afc-20d2d93b06f0

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
import Theorems.hex_d4.hex_02.Thm_GlobalTheory_BK_HatInj_exists_lastMax
import Theorems.hex_25.hex_c0.Thm_GlobalTheory_BK_mem_R
import Theorems.hex_77.hex_76.Thm_GlobalTheory_BK_rad_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]
namespace GlobalTheory.BK.HatInj
theorem _root_.solution {O : Type} [CommRing O] [Algebra O K] [IsUnitBall O K] {h : K⟦X⟧}
    (hh : h ∈ Rpi O K l e) (h0 : h ≠ 0) :
    ∃ d, LastMax (fun n => ‖coeff n h‖ * rad l (1 / e) ^ n) d := by
  have hmem : Tendsto (fun n => ‖coeff n h‖ * rad l (1 / (e : ℝ)) ^ n) atTop (𝓝 0) :=
    mem_R.mp (show h ∈ R O K l (1 / (e : ℝ)) from hh)
  obtain ⟨n₀, hn₀⟩ : ∃ n, coeff n h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (PowerSeries.ext fun n => by simpa using hc n)
  exact exists_lastMax hmem (mul_pos (norm_pos_iff.mpr hn₀) (pow_pos (rad_pos l _) n₀))
end GlobalTheory.BK.HatInj
