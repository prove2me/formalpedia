-- Prove2me | solution 1 for GlobalTheory.Pst.exists_kummer_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:47.394152+00:00
-- url     : https://prove2.me/submissions/0c1192c4-b0eb-46be-9636-8fc95d4ba648

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open GlobalTheory GlobalTheory.Pst
variable (l : ℕ) [Fact l.Prime]
variable {l} (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution : ∃ g, kummer P g ≠ 0 := by
  by_contra hc
  push Not at hc
  have : IsGalois ℚ_[l] (Om l) := {}
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[l]) (lRoot l 1)).2
    fun g => (kummer_eq_zero_iff P g).mp (hc g) 1
  have h1 : x ^ l = (l : ℚ_[l]) := by
    apply (algebraMap ℚ_[l] (Om l)).injective
    rw [map_pow, hx, lRoot_succ, lRoot_zero, map_natCast]
  have h2 := congrArg Padic.valuation h1
  rw [Padic.valuation_pow, Padic.valuation_p] at h2
  have h3 : (l : ℤ) ∣ 1 := ⟨_, h2.symm⟩
  exact (Fact.out : l.Prime).not_dvd_one (by exact_mod_cast h3)
end GlobalTheory.Pst
