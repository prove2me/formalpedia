-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.mul_elem_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T04:02:08.110153+00:00
-- url     : https://prove2.me/submissions/fb24acc1-251a-4584-8a77-e32ff2fc84b6

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
import Theorems.hex_bc.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_mul_elem_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
variable {N : ℕ}
variable {j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
theorem _root_.solution {L : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerUni L) (hd : IsBlockDiag j L) {ca cb : Fin N}
    (hlt : ca < cb) (hblk : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j)) (t : ℂ) :
    IsLowerUni (L * (1 + Matrix.single cb ca t)) ∧ IsBlockDiag j (L * (1 + Matrix.single cb ca t)) := by
  refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, fun a b hab => ?_⟩
  · rw [mul_elem_apply, hL.1]
    split_ifs with e
    · subst e
      rw [hL.2 _ _ hlt, zero_mul, add_zero]
    · rw [add_zero]
  · rw [mul_elem_apply, hL.2 _ _ hab]
    split_ifs with e
    · subst e
      rw [hL.2 _ _ (hab.trans hlt), zero_mul, add_zero]
    · rw [add_zero]
  · rw [mul_elem_apply, hd a b hab]
    split_ifs with e
    · subst e
      rw [hd a cb fun e' => hab (e'.trans hblk.symm), zero_mul, add_zero]
    · rw [add_zero]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
