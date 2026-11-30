-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.gg_dh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:49.18749+00:00
-- url     : https://prove2.me/submissions/232fee01-9392-446d-849e-98277b65fe2e

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Theorems.hex_37.hex_74.Thm_GlobalTheory_CompanionTheory_ConeZig_bm_apply
import Theorems.hex_17.hex_44.Thm_GlobalTheory_CompanionTheory_ConeZig_BB_apply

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)
variable {V : ObjectProperty C} (hWV : ∀ α, W α ≤ V) (z : Ch A V 2)
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution (k : ℕ) : (KK A W).dh 0 (2 * k + 1) (gg b hWV z k) = - BB b 0 (2 * k) (aa hWV z k) := by
  funext i
  rw [dh_apply, Fin.sum_univ_two]
  have h0 : resB A (cap_le W 0 i) (gg b hWV z k (fc 0 i)) = (CH.mulP _).cupC rfl (resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k))
      (resB A (capT_at i 1) (b (i.1 1))) := by
    have e : (fc 0 i).1 0 = i.1 1 := rfl
    have e' := x_congr b e (V := capT W i.1) (fun _ h => h _) (capT_at i 1)
    exact congrArg ((CH.mulP _).cupC rfl (resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k))) e'
  have h1 : resB A (cap_le W 1 i) (gg b hWV z k (fc 1 i)) = (CH.mulP _).cupC rfl (resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k))
      (resB A (capT_at i 0) (b (i.1 0))) := by
    have e : (fc 1 i).1 0 = i.1 0 := rfl
    have e' := x_congr b e (V := capT W i.1) (fun _ h => h _) (capT_at i 0)
    exact congrArg ((CH.mulP _).cupC rfl (resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k))) e'
  have hL : LL b i (Fin.last 0).castSucc (Fin.last 1) = resB A (capT_at i 0) (b (i.1 0)) - resB A (capT_at i 1) (b (i.1 1)) := rfl
  rw [h0, h1, Pi.neg_apply, BB_apply, hL, bm_apply]
  have hy : resB A (cap_le W (Fin.last 1) i) (aa hWV z k (fc (Fin.last 1) i)) = resB A (capV hWV i) (cupPowC (V.ι ⋙ A) z k) := rfl
  rw [hy, map_sub]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  abel
end GlobalTheory.CompanionTheory.ConeZig
