-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.BB_dh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:57.692033+00:00
-- url     : https://prove2.me/submissions/6059fe87-4ef7-496a-b426-3ab700610019

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Theorems.hex_94.hex_93.Thm_GlobalTheory_CompanionTheory_ConeZig_res_bm
import Theorems.hex_37.hex_d3.Thm_GlobalTheory_CompanionTheory_ConeZig_bm_add
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_CompanionTheory_ConeZig_bm_congr
import Theorems.hex_b6.hex_4a.Thm_GlobalTheory_CompanionTheory_ConeZig_LL_add
import Theorems.hex_63.hex_d9.Thm_GlobalTheory_CompanionTheory_ConeZig_res_LL
import Theorems.hex_17.hex_44.Thm_GlobalTheory_CompanionTheory_ConeZig_BB_apply
import Theorems.hex_b3.hex_b9.Thm_GlobalTheory_CompanionTheory_ConeZig_neg_one_smul_cancel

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
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution (p q : ℕ) (x : (KK A W).X p q) :
    (KK A W).dh (p + 1) (q + 1) (BB b p q x) = BB b (p + 1) q ((KK A W).dh p q x) := by
  funext i
  rw [dh_apply, BB_apply, dh_apply, map_sum]
  have hS : ∀ k : Fin (p + 2), bm (cap_le W (Fin.last (p + 2)) i)
      (LL b i (Fin.last (p + 1)).castSucc (Fin.last (p + 2))) q
      ((-1 : ℤ) ^ (k : ℕ) • resB A (cap_le W k (fc (Fin.last (p + 2)) i)) (x (fc k (fc (Fin.last (p + 2)) i)))) =
      (-1 : ℤ) ^ (k : ℕ) • bm (fun _ h _ => h _) (LL b i (Fin.last (p + 1)).castSucc (Fin.last (p + 2))) q
        (x (fc k (fc (Fin.last (p + 2)) i))) := fun k => by rw [map_zsmul]; rfl
  have h1 : ∀ j : Fin (p + 1), resB A (cap_le W j.castSucc.castSucc i) (BB b p q x (fc j.castSucc.castSucc i)) =
      bm (fun _ h _ => h _) (LL b i (Fin.last (p + 1)).castSucc (Fin.last (p + 2))) q
        (x (fc j.castSucc (fc (Fin.last (p + 2)) i))) := by
    intro j
    have e : fc (Fin.last (p + 1)) (fc j.castSucc.castSucc i) = fc j.castSucc (fc (Fin.last (p + 2)) i) := by
      refine Subtype.ext (funext fun t => congrArg i.1 ?_)
      have := j.2
      have := t.2
      apply Fin.ext
      simp only [Function.comp, CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    have ha : (fc j.castSucc.castSucc i).1 (Fin.last p).castSucc = i.1 (Fin.last (p + 1)).castSucc := by
      refine congrArg i.1 ?_
      have := j.2
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    have hc : (fc j.castSucc.castSucc i).1 (Fin.last (p + 1)) = i.1 (Fin.last (p + 2)) := by
      refine congrArg i.1 ?_
      have := j.2
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    rw [BB_apply, res_bm _ _ (fun _ h _ => h _), res_LL b i _ _ _ _ _ _ ha hc]
    exact bm_congr (f := fun i : Idx (p + 1) N => capT W i.1) x e _ _ _
  have h2 : resB A (cap_le W (Fin.last (p + 1)).castSucc i) (BB b p q x (fc (Fin.last (p + 1)).castSucc i)) =
      bm (fun _ h _ => h _) (LL b i (Fin.last p).castSucc.castSucc (Fin.last (p + 2))) q
        (x (fc (Fin.last (p + 1)) (fc (Fin.last (p + 2)) i))) := by
    have e : fc (Fin.last (p + 1)) (fc (Fin.last (p + 1)).castSucc i) = fc (Fin.last (p + 1)) (fc (Fin.last (p + 2)) i) := by
      refine Subtype.ext (funext fun t => congrArg i.1 ?_)
      have := t.2
      apply Fin.ext
      simp only [Function.comp, CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    have ha : (fc (Fin.last (p + 1)).castSucc i).1 (Fin.last p).castSucc = i.1 (Fin.last p).castSucc.castSucc := by
      refine congrArg i.1 ?_
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    have hc : (fc (Fin.last (p + 1)).castSucc i).1 (Fin.last (p + 1)) = i.1 (Fin.last (p + 2)) := by
      refine congrArg i.1 ?_
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    rw [BB_apply, res_bm _ _ (fun _ h _ => h _), res_LL b i _ _ _ _ _ _ ha hc]
    exact bm_congr (f := fun i : Idx (p + 1) N => capT W i.1) x e _ _ _
  have h3 : resB A (cap_le W (Fin.last (p + 2)) i) (BB b p q x (fc (Fin.last (p + 2)) i)) =
      bm (fun _ h _ => h _) (LL b i (Fin.last p).castSucc.castSucc (Fin.last (p + 1)).castSucc) q
        (x (fc (Fin.last (p + 1)) (fc (Fin.last (p + 2)) i))) := by
    have ha : (fc (Fin.last (p + 2)) i).1 (Fin.last p).castSucc = i.1 (Fin.last p).castSucc.castSucc := by
      refine congrArg i.1 ?_
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    have hc : (fc (Fin.last (p + 2)) i).1 (Fin.last (p + 1)) = i.1 (Fin.last (p + 1)).castSucc := by
      refine congrArg i.1 ?_
      apply Fin.ext
      simp only [CrystallineSemistableComparison.Auxff.sa_val, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega
    rw [BB_apply, res_bm _ _ (fun _ h _ => h _), res_LL b i _ _ _ _ _ _ ha hc]
  simp only [hS]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := p + 1)]
  refine (add_assoc _ _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_)
  · rw [h1]; rfl
  · rw [h2, h3, LL_add b i (Fin.last p).castSucc.castSucc (Fin.last (p + 2)) (Fin.last (p + 1)).castSucc, bm_add]
    simp only [Fin.val_castSucc, Fin.val_last, smul_add, pow_succ]
    exact neg_one_smul_cancel _ _ _
end GlobalTheory.CompanionTheory.ConeZig
