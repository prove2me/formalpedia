-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.LinPow.pderiv_linRoot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:00.873168+00:00
-- url     : https://prove2.me/submissions/b7658317-446d-4212-ac88-29db1ab0f7b3

import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_c4.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPower
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Top_LinPow_pderiv_linRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.LinPow
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.LinPow
theorem _root_.solution (u : Wt Ψ N) (τ : Ψ) (i : Fin N) (D : ℕ) :
    pderiv (τ, i) (linRoot u ^ (D + 1)) =
      C (-(((D : ℝ) + 1) * u τ i)) * linRoot u ^ D := by
  rw [Derivation.leibniz_pow, pderiv_linRoot]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  simp only [map_neg, map_mul, map_add, map_natCast, map_one]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Top.LinPow
