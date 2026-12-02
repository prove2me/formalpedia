-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.minus_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:16.241162+00:00
-- url     : https://prove2.me/submissions/db67c70b-d1f4-41fe-82f3-dfdb88894cdd

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_5c.hex_6b.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_minus_m
import Theorems.hex_8c.hex_a6.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_io_fn
import Theorems.hex_55.hex_1d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wt
import Theorems.hex_88.hex_84.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_wti
import Theorems.hex_04.hex_00.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_block_twist
import Theorems.hex_d9.hex_48.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_frame_step
import Theorems.hex_8b.hex_c6.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_mem_zfns
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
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
private theorem commute_io_eU (g : A) (a : S) (i j : Fin 2) : Commute (io g : SlopeTestRemainingChoices S A) (eU a i j) := by
  show (io g : SlopeTestRemainingChoices S A) * eU a i j = eU a i j * io g
  refine Matrix.ext fun x y => ?_
  simp only [io, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, eU, Matrix.of_apply]
  split_ifs <;> simp
private theorem star_eU_apply_swap (a : S) (i j : Fin 2) : star (eU a i j : SlopeTestRemainingChoices S A) = eU a j i := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.star_apply]
  simp only [eU, Matrix.of_apply]
  have hiff : (y a = i ∧ x a = j ∧ ∀ b, b ≠ a → y b = x b) ↔ (x a = j ∧ y a = i ∧ ∀ b, b ≠ a → x b = y b) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun b hb => (h3 b hb).symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun b hb => (h3 b hb).symm⟩
  by_cases h : x a = j ∧ y a = i ∧ ∀ b, b ≠ a → x b = y b
  · rw [if_pos (hiff.2 h), if_pos h, star_one]
  · rw [if_neg (mt hiff.1 h), if_neg h, star_zero]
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
theorem _root_.solution (hfree : fw.Free a) (ihc : Commute (io f : SlopeTestRemainingChoices S A) fw.c) (mm1 : Ya - 1 ∈ fw.inv) (UU : SlopeTestRemainingChoices S A) (ihF : fw.F * (io f * UU) = io f * fw.F) :
    (fw.minus L a Ya).F * (io f * (ins a (lift0 (Uinv (A := A) (star s))) * UU)) =
      io f * (fw.minus L a Ya).F := by
  have hfl : FreeOf a (fw.l L (Ya - 1)) := fun i j => by
    unfold Formalism.FourierDecayAlt.Fr.FrameData.l Fr.kapL
    exact ((commute_io_eU _ a i j).symm).add_right (((commute_io_eU _ a i j).symm).mul_right (hfree.2.2.2.2.2.2.2.2 (Ya - 1) i j))
  have hfm : FreeOf a (fw.m L Ya) := fun i j => by
    have hs : Commute (eU a i j) (star (fw.l L (Ya - 1))) := by
      have h := (hfl j i).star_star
      rwa [star_eU_apply_swap] at h
    unfold Formalism.FourierDecayAlt.Fr.FrameData.m Formalism.FourierDecayAlt.Fr.FrameData.di Formalism.FourierDecayAlt.Fr.FrameData.d Fr.wti Fr.wt
    exact (((hfree.2.2.2.2.2.2.2.1 i j).mul_right ((commute_io_eU _ a i j).symm.pow_right _)).mul_right hs).mul_right
      (((commute_io_eU _ a i j).symm.pow_right _).mul_right (hfree.2.2.2.2.2.2.1 i j))
  have hD : FreeOf2 a (!![io L.ζbi, 0; 0, io L.ζi] * !![1, 0; io L.GG * fw.m L Ya, io L.GG] : M2 (SlopeTestRemainingChoices S A)) := by
    rw [Matrix.mul_fin_two]
    intro p q i j
    have hio : ∀ g : A, Commute (eU a i j) (io g : SlopeTestRemainingChoices S A) := fun g => (commute_io_eU g a i j).symm
    fin_cases p <;> fin_cases q
    · exact ((hio _).mul_right (Commute.one_right _)).add_right ((Commute.zero_right _).mul_right ((hio _).mul_right (hfm i j)))
    · exact ((hio _).mul_right (Commute.zero_right _)).add_right ((Commute.zero_right _).mul_right (hio _))
    · exact ((Commute.zero_right _).mul_right (Commute.one_right _)).add_right ((hio _).mul_right ((hio _).mul_right (hfm i j)))
    · exact ((Commute.zero_right _).mul_right (Commute.zero_right _)).add_right ((hio _).mul_right (hio _))
  have hz := mem_zfns L
  have hE := block_twist hW.f_fi hW.fi_f (star s) (io L.ζbi) (io L.ζi) (io L.GG) (fw.m L Ya) (hW.io_fn hz.2.2.2.1)
    (hW.io_fn hz.2.1) (hW.io_fn hz.2.2.2.2.1)
    (minus_m (hW := hW) (fw := fw) (hF := hF) (Ya := Ya) (ihx := ihx) (ihl := ihl) (ihc := ihc) (mm1 := mm1))
  exact frame_step hW.f_fi a (star s) _ fw.F UU hD hfree.2.2.1 ihF hE
end Formalism.FourierDecayAlt.P5.TwistedTransfer
