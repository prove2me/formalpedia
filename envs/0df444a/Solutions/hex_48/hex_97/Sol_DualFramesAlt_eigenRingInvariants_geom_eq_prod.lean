-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.geom_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:24.200499+00:00
-- url     : https://prove2.me/submissions/cb540bd4-b1b7-4aa0-8019-f342640ed4e8

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_81.hex_a3.Thm_DualFramesAlt_eigenRingInvariants_mem_PRt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {ζ0 : O} (hζ0 : IsPrimitiveRoot ζ0 l) :
    toO (∑ j ∈ Finset.range l, (1 + X : PowerSeries ℤ_[l]) ^ j) = ∏ ζ ∈ PRt l O, (X - C (ζ - 1)) := by
  have h1 := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ0
  rw [Polynomial.cyclotomic_prime] at h1
  have h2 := congrArg (Polynomial.aeval (1 + X : PowerSeries O)) h1
  have hC : ∀ μ : O, algebraMap O (PowerSeries O) μ = C μ := fun μ => rfl
  simp only [map_sum, map_pow, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hC] at h2
  have hPR : PRt l O = primitiveRoots l O := by
    ext z
    rw [mem_primitiveRoots hl.out.pos, mem_PRt]
  rw [hPR]
  simp only [map_sum, map_pow, map_add, map_one, map_X]
  rw [h2]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [map_sub C, map_one]
  ring
end DualFramesAlt.eigenRingInvariants
