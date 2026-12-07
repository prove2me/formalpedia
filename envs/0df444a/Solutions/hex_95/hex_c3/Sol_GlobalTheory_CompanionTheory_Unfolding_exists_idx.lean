-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unfolding.exists_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:02.91234+00:00
-- url     : https://prove2.me/submissions/fc2f3f07-92b5-480d-bee3-6eb4b503cf68

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_CompanionTheory_Unfolding_exists_T_zpow
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}
namespace GlobalTheory.CompanionTheory.Unfolding
theorem _root_.solution {γ : Idx L → SL(2, ℤ)} (hγ : ∀ p, γ p 1 0 = L * p.1.2 ∧ γ p 1 1 = p.1.1)
    (g : SL(2, ℤ)) (c : ℤ) (h10 : g 1 0 = L * c) (h11 : 0 < g 1 1) :
    ∃ (p : Idx L) (n : ℤ), g = T ^ n * γ p := by
  have dg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  have e : (((g 1 1).toNat : ℕ) : ℤ) = g 1 1 := Int.toNat_of_nonneg h11.le
  have hcop : IsCoprime ((L : ℤ) * c) (((g 1 1).toNat : ℕ) : ℤ) := by
    rw [e, ← h10]; exact ⟨-(g 0 1), g 0 0, by linarith⟩
  let p : Idx L := ⟨((g 1 1).toNat, c), by
    refine ⟨?_, hcop⟩
    show 0 < (g 1 1).toNat
    omega⟩
  obtain ⟨n, hn⟩ := exists_T_zpow g (γ p) (by rw [h10, (hγ p).1]) (by rw [(hγ p).2]; exact e.symm)
  exact ⟨p, n, hn⟩
end GlobalTheory.CompanionTheory.Unfolding
