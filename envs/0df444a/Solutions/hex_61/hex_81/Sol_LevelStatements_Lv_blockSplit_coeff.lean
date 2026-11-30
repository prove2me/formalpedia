-- Prove2me | solution 1 for LevelStatements.Lv.blockSplit_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:37:58.368262+00:00
-- url     : https://prove2.me/submissions/03fd7b8b-ef78-405c-b728-cee6e029b563

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace LevelStatements.Lv
open PowerSeries
section Ln03DescendDvd
variable {O : Type} [CommRing O]
private theorem div_eq_and_mod_eq_of_mul_add_eq {m j r n : ℕ} (hm : 0 < m) (hr : r < m) (h : m * j + r = n) :
    n / m = j ∧ n % m = r :=
  (Nat.div_mod_unique hm).mpr ⟨by omega, hr⟩
end Ln03DescendDvd
end LevelStatements.Lv
end
end

set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]
namespace LevelStatements.Lv
theorem _root_.solution {m : ℕ} (hm : 0 < m) (b : Fin m → PowerSeries O) :
    powerSeriesBlockSplit m (fun n => coeff (n / m) (b ⟨n % m, Nat.mod_lt _ hm⟩)) = b := by
  funext i
  ext j
  simp only [powerSeriesBlockSplit, coeff_mk]
  obtain ⟨h1, h2⟩ := div_eq_and_mod_eq_of_mul_add_eq hm i.isLt (rfl : m * j + (i : ℕ) = m * j + i)
  have hfin : (⟨(m * j + (i : ℕ)) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext h2
  rw [hfin, h1]
end LevelStatements.Lv
