-- Prove2me | solution 1 for GlobalTheory.total_fractions_isArtinian_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:40:35.196355+00:00
-- url     : https://prove2.me/submissions/5798fc97-a8f6-4abc-a71d-af43474f3573

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
import Theorems.hex_2e.hex_69.Thm_GlobalTheory_mem_minimalPrimes_of_disjoint_nonZeroDivisors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R] [IsReduced R]
    [IsNoetherianRing R] : IsArtinianRing (FractionRing R) ∧ IsReduced (FractionRing R) := by
  have hN : IsNoetherianRing (FractionRing R) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors R) _ inferInstance
  have hRed : IsReduced (FractionRing R) := inferInstance
  refine ⟨?_, hRed⟩
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨hN, Ring.krullDimLE_zero_iff.mpr fun P hP => ?_⟩
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have key : ∀ (Q : Ideal (FractionRing R)), Q.IsPrime →
      Q.comap (algebraMap R (FractionRing R)) ∈ minimalPrimes R := by
    intro Q hQ
    have h := (IsLocalization.isPrime_iff_isPrime_disjoint (nonZeroDivisors R) (FractionRing R) Q).1 hQ
    haveI := h.1
    exact mem_minimalPrimes_of_disjoint_nonZeroDivisors _ h.2.symm
  have h1 := key P hP
  have h2 := key M hM.isPrime
  have hle : M.comap (algebraMap R (FractionRing R)) ≤ P.comap (algebraMap R (FractionRing R)) :=
    h2.2 ⟨h1.1.1, bot_le⟩ (Ideal.comap_mono hPM)
  have : P = M := by
    rw [← IsLocalization.map_comap (nonZeroDivisors R) (FractionRing R) P,
      ← IsLocalization.map_comap (nonZeroDivisors R) (FractionRing R) M]
    exact congrArg _ (le_antisymm (Ideal.comap_mono hPM) hle)
  exact this ▸ hM
end GlobalTheory
