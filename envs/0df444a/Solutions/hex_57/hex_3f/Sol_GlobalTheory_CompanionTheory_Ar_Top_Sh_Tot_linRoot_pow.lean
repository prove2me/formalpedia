-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Sh_Tot_linRoot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:02:22.722982+00:00
-- url     : https://prove2.me/submissions/838f1259-b70b-4f32-8a85-e34170633294

import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_c4.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPower
import Theorems.hex_1e.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Top_LinPow_degFl_sum_pderiv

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
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution :
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ : Ψ) (u : Wt Ψ N), Sh j τ (linRoot u ^ (dimFl Ψ N + 1)) = -(((dimFl Ψ N : ℝ) + 1) * flagDeg u * ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u τ i) ∧ Tot τ (linRoot u ^ (dimFl Ψ N + 1)) = -(((dimFl Ψ N : ℝ) + 1) * flagDeg u * ∑ i, u τ i) := by
  intro Ψ _ _ N j τ u
  exact ⟨GlobalTheory.CompanionTheory.Ar.Top.LinPow.degFl_sum_pderiv u τ _,
    GlobalTheory.CompanionTheory.Ar.Top.LinPow.degFl_sum_pderiv u τ Finset.univ⟩
end GlobalTheory.CompanionTheory.Ar.Top
