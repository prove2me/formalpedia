-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Dv.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:18.57122+00:00
-- url     : https://prove2.me/submissions/fcdcc29f-ab8c-4372-92a7-b42790e9eea5

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Theorems.hex_75.hex_2f.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_peel1
import Theorems.hex_20.hex_1e.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_van_of_dvd
import Theorems.hex_cd.hex_87.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_Dv_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {O LL : Type*} [CommRing O] [Field LL] [Algebra O LL] {A Z : Type*}
  (ev : Z → A → PowerSeries LL)
variable {ev}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
namespace Dv
theorem _root_.solution {y : Z → PowerSeries LL} (H : Dv ev O y) {z z' : Z} {u u' : PowerSeries LL}
    (hy : y z = X * u) (hu : IsUnit u) (hy' : y z' = X * u') (N : ℕ) (a b : A) (x : LL)
    (h : ∀ i < N, coeff i (ev z a) = x * coeff i (ev z b)) :
    ∀ i < N, coeff i (ev z' a) = x * coeff i (ev z' b) := by
  obtain ⟨pa, a', ha⟩ := H.expand N a
  obtain ⟨pb, b', hb⟩ := H.expand N b
  have hexp : ∀ w, ev w a - C x * ev w b = ∑ k ∈ range N, C (algebraMap O LL (pa k) - x * algebraMap O LL (pb k)) * y w ^ k
      + y w ^ N * (ev w a' - C x * ev w b') := by
    intro w
    have hs : ∑ k ∈ range N, C (algebraMap O LL (pa k) - x * algebraMap O LL (pb k)) * y w ^ k
        = ∑ k ∈ range N, C (algebraMap O LL (pa k)) * y w ^ k - C x * ∑ k ∈ range N, C (algebraMap O LL (pb k)) * y w ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, map_mul]
      ring
    rw [hs, ha w, hb w]
    ring
  have hc : ∀ k < N, algebraMap O LL (pa k) - x * algebraMap O LL (pb k) = 0 :=
    Formalism.MainNotions.N.Ln34.LevelExpansions.peel1 hy hu (hexp z) (fun i hi => by
      rw [map_sub, coeff_C_mul, h i hi, sub_self])
  intro i hi
  have hz' : ev z' a - C x * ev z' b = y z' ^ N * (ev z' a' - C x * ev z' b') := by
    rw [hexp z', Finset.sum_eq_zero (fun k hk => by rw [hc k (Finset.mem_range.mp hk), map_zero, zero_mul]), zero_add]
  have h1 := Formalism.MainNotions.N.Ln34.LevelExpansions.van_of_dvd (G := ev z' a' - C x * ev z' b') hy' N i hi
  rw [← hz', map_sub, coeff_C_mul] at h1
  exact sub_eq_zero.mp h1
end Dv
end Formalism.MainNotions.N.Ln34.LevelExpansions
