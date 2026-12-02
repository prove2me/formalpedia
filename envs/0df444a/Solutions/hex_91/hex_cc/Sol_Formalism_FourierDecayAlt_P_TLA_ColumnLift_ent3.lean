-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.ent3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:31.719906+00:00
-- url     : https://prove2.me/submissions/32c080d3-dbdf-4d09-bddf-168fd584b33d

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_1a.hex_5f.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_kLf
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution {L : LevelData A r} {st : Start A} {n : ℕ} {Lf : ℕ → ℕ → A → Prop} (hS : LiftSys L st n Lf)
    {α β γ : SlopeTestRemainingChoices S A} (hα : kMat st α) (hβ : kMat st β) (hγ : kMat st γ) {u : A} (hu : Lf n (3 * (r + 1) * n) u)
    (e e' : Ix S) : Lf n (7 * (r + 1) * n) ((α * (io u * β - β * io u) * γ : SlopeTestRemainingChoices S A) e e') := by
  have hk : ∀ (M : SlopeTestRemainingChoices S A), kMat st M → ∀ i j, Lf 0 0 (M i j) := fun M hM i j => kLf hS (hM i j)
  have hsum : ∀ {o κ : ℕ} (f : Ix S → A), (∀ k ∈ (Finset.univ : Finset (Ix S)), Lf o κ (f k)) →
      Lf o κ (∑ k, f k) := fun f hf =>
    Finset.sum_induction _ _ (fun a b ha hb => hS.add ha hb) (hS.zero _ _) hf
  have hsub : ∀ {o κ : ℕ} {a b : A}, Lf o κ a → Lf o κ b → Lf o κ (a - b) := by
    intro o κ a b ha hb
    have := hS.add ha (hS.smul (-1 : ℂ) hb)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have hle : 3 * (r + 1) * n ≤ 5 * (r + 1) * n := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    norm_num
  have hD : ∀ k m, Lf n (5 * (r + 1) * n) ((io u * β - β * io u : SlopeTestRemainingChoices S A) k m) := by
    intro k m
    have e1 : (io u * β - β * io u : SlopeTestRemainingChoices S A) k m = u * β k m - β k m * u := by simp [io]
    rw [e1]
    refine hsub ?_ ?_
    · exact hS.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (hS.mul hu (hk β hβ k m))
    · exact hS.mono (le_of_eq (by ring)) (le_trans (le_of_eq (by ring)) hle) (hS.mul (hk β hβ k m) hu)
  simp only [Matrix.mul_apply]
  refine hsum _ (fun m _ => ?_)
  have h1 : Lf n (5 * (r + 1) * n) (∑ k, α e k * (io u * β - β * io u : SlopeTestRemainingChoices S A) k m) :=
    hsum _ (fun k _ => hS.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (hS.mul (hk α hα e k) (hD k m)))
  exact hS.mono (le_of_eq (by ring)) (le_of_eq (by ring)) (hS.mul h1 (hk γ hγ m e'))
end Formalism.FourierDecayAlt.P.TLA.ColumnLift
