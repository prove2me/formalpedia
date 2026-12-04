-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCris.eq_of_factorial_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:14.013579+00:00
-- url     : https://prove2.me/submissions/ff6f63cc-61be-4848-8ea9-431dc0e5f49a

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
namespace GlobalTheory.CompanionTheory.LatCris
theorem _root_.solution {B : Type} [CommRing B] [Algebra ℚ B] {l : ℕ} (hl : l ≠ 0) (M n : ℕ)
    {D b : B} (h : (n.factorial : B) * D = b ^ n) :
    D = (l : B) ^ (M * n) * (((n.factorial : ℚ))⁻¹ • (((l : ℚ) ^ M)⁻¹ • b) ^ n) := by
  have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [smul_pow, ← h, Algebra.smul_def, Algebra.smul_def]
  have e1 : (l : B) = algebraMap ℚ B (l : ℚ) := (map_natCast _ _).symm
  have e2 : (n.factorial : B) = algebraMap ℚ B (n.factorial : ℚ) := (map_natCast _ _).symm
  rw [e1, e2, ← map_pow, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  have e3 : (l : ℚ) ^ (M * n) * (n.factorial : ℚ)⁻¹ * (((l : ℚ) ^ M)⁻¹) ^ n * (n.factorial : ℚ) = 1 := by
    rw [pow_mul, inv_pow]
    have : ((l : ℚ) ^ M) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hl')
    field_simp
  rw [e3, map_one, one_mul]
end GlobalTheory.CompanionTheory.LatCris
