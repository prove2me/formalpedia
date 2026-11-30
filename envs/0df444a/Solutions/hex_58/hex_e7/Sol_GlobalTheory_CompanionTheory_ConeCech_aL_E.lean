-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.aL_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:31.023509+00:00
-- url     : https://prove2.me/submissions/4d76477f-abc6-4afb-8210-308e0b3b77b7

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_succ
import Theorems.hex_d0.hex_60.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_cocycle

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
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution {p : ℕ} (β : Fin (p + 2) → Co A 1) :
    ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • (CH.mulP A).cupC (by omega : 1 + p = p + 1) (β (j.succAbove 0)) (aL A (β ∘ j.succAbove)) =
      - aL A β := by
  have h0 := aL_cocycle A β
  rw [Fin.sum_univ_succ] at h0
  rw [Fin.sum_univ_succ]
  have e0 : β ∘ (0 : Fin (p + 2)).succAbove = fun i => β i.succ := by
    funext i; simp
  rw [e0] at h0 ⊢
  generalize hM : (CH.mulP A).cupC (by omega : 1 + p = p + 1) = M
  have h1 : ∑ i : Fin (p + 1), (-1 : ℤ) ^ ((Fin.succ i : Fin (p + 2)) : ℕ) • aL A (β ∘ (Fin.succ i).succAbove) = -aL A fun i => β i.succ := by
    refine eq_neg_of_add_eq_zero_right ?_
    simpa using h0
  have h2 : ∑ j : Fin (p + 1), (-1 : ℤ) ^ ((Fin.succ j : Fin (p + 2)) : ℕ) • M (β ((Fin.succ j).succAbove 0)) (aL A (β ∘ (Fin.succ j).succAbove)) =
      - M (β 0) (aL A fun i => β i.succ) := by
    rw [← map_neg, ← h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Fin.succ_succAbove_zero]
  rw [h2, aL_succ, hM]
  simp only [map_sub, LinearMap.sub_apply, Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove]
  have : (Fin.succ 0 : Fin (p + 2)) = 1 := rfl
  rw [this]
  abel
end GlobalTheory.CompanionTheory.ConeCech
