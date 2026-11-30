-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.minus_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:54.259125+00:00
-- url     : https://prove2.me/submissions/41f31353-31e8-4ee6-8469-04ca11710100

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_55.hex_1d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wt
import Theorems.hex_88.hex_84.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wti
import Theorems.hex_f9.hex_a5.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_di_d
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_c7.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr8_di_d
import Theorems.hex_21.hex_08.Thm_Formalism_FourierDecayAlt_P_Fr9_di_d
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e


section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
namespace TwistedTransfer
section Frame
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
private theorem cj_mul_of_mul_inv_eq_one {f fi : A} (h1 : f * fi = 1) (x y : SlopeTestRemainingChoices S A) :
    cj f fi (x * y) = cj f fi x * cj f fi y := by
  have hff : (io f : SlopeTestRemainingChoices S A) * io fi = 1 := by
    unfold io; rw [← map_mul (Matrix.scalar (Ix S)), h1, map_one]
  unfold cj
  calc io fi * (x * y) * io f = io fi * x * (io f * io fi) * y * io f := by
        rw [hff, mul_one]; simp only [mul_assoc]
    _ = io fi * x * io f * (io fi * y * io f) := by simp only [mul_assoc]
private theorem cj_eq_self_of_commute {f fi : A} (h2 : fi * f = 1) (x : SlopeTestRemainingChoices S A) (hx : Commute (io f : SlopeTestRemainingChoices S A) x) :
    cj f fi x = x := by
  have hfi : (io fi : SlopeTestRemainingChoices S A) * io f = 1 := by
    unfold io; rw [← map_mul (Matrix.scalar (Ix S)), h2, map_one]
  unfold cj
  rw [mul_assoc, ← hx.eq, ← mul_assoc, hfi, one_mul]
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
section Older
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y)) (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF ihx ihl
end Older
section Letters
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw) (a : S)
  (Ya : ℂ) (m0 : Ya ∈ fw.inv)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y))
  (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF m0 ihx ihl
end Letters
end Frame
end TwistedTransfer
end Formalism.FourierDecayAlt.P5
end
end

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw) (a : S)
  (Ya : ℂ) (m0 : Ya ∈ fw.inv)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y))
  (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF m0 ihx ihl
omit m0
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution (ihc : Commute (io f : SlopeTestRemainingChoices S A) fw.c) (mm1 : Ya - 1 ∈ fw.inv) : Tw f fi (star s) (fw.m L Ya) := by
  obtain ⟨hcc, hcc'⟩ := hF.c_ci
  have hci : Commute (io f : SlopeTestRemainingChoices S A) fw.ci := by
    show (io f : SlopeTestRemainingChoices S A) * fw.ci = fw.ci * io f
    calc (io f : SlopeTestRemainingChoices S A) * fw.ci = fw.ci * fw.c * io f * fw.ci := by rw [hcc', one_mul]
      _ = fw.ci * (io f * fw.c) * fw.ci := by rw [ihc.eq]; simp only [mul_assoc]
      _ = fw.ci * io f := by rw [mul_assoc, mul_assoc, hcc, mul_one]
  have hdi : Commute (io f : SlopeTestRemainingChoices S A) (fw.di L) := by
    unfold Formalism.FourierDecayAlt.Fr.FrameData.di
    exact hci.mul_right ((WaveHyp.wti (S := S) hW).pow_right _)
  have hd : Commute (io f : SlopeTestRemainingChoices S A) (fw.d L) := by
    unfold Formalism.FourierDecayAlt.Fr.FrameData.d
    exact ((WaveHyp.wt (S := S) hW).pow_right _).mul_right ihc
  have hstar : ∀ x : A, star (io x : SlopeTestRemainingChoices S A) = io (star x) := by
    intro x
    first
      | (unfold io
         rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
         rfl)
      | (refine Matrix.ext fun i j => ?_
         simp [io, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.star_apply]
         split_ifs <;> simp_all)
  have hsf : star fi = f := by rw [← hW.star_f, star_star]
  have cjs : ∀ z : SlopeTestRemainingChoices S A, cj f fi (star z) = star (cj f fi z) := by
    intro z
    unfold cj
    rw [star_mul, star_mul, hstar, hstar, hW.star_f, hsf, mul_assoc]
  have hl : cj f fi (fw.l L (Ya - 1)) = fw.l L (Ya - 1) - s • (1 : SlopeTestRemainingChoices S A) := ihl (Ya - 1) mm1
  show cj f fi (fw.di L * star (fw.l L (Ya - 1)) * fw.d L) =
    fw.di L * star (fw.l L (Ya - 1)) * fw.d L - star s • (1 : SlopeTestRemainingChoices S A)
  rw [cj_mul_of_mul_inv_eq_one hW.f_fi, cj_mul_of_mul_inv_eq_one hW.f_fi, cj_eq_self_of_commute hW.fi_f _ hdi, cj_eq_self_of_commute hW.fi_f _ hd, cjs, hl,
    star_sub, star_smul, star_one, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, di_d L fw hcc']
end Formalism.FourierDecayAlt.P5.TwistedTransfer
