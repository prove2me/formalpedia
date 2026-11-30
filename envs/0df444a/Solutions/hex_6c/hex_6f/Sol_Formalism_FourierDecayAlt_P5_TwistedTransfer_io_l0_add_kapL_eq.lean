-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.io_l0_add_kapL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:44.606333+00:00
-- url     : https://prove2.me/submissions/7723f2ce-11c8-4e2b-a3be-e832594b1b8b

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_e4.hex_37.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_embed_lowering_constant
import Theorems.hex_8b.hex_c6.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_mem_zfns
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_94.hex_65.Thm_Formalism_FourierDecayAlt_P_Fr6_embed_lowering_constant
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



set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {L : R.LevelData A r} {st : Fr.Start A} {f fi : A} {s : ℂ}
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y)) (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF ihx ihl
omit ihx ihl
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution : ∀ Y, ∀ Ya ∈ fw.inv, io (L.l0 Y) + Fr.kapL L * (fw.xi Ya * fw.ee Y * fw.x Ya) =
    fw.xi Ya * fw.l L Y * fw.x Ya := by
  intro Y Ya hYa
  obtain ⟨h1, h2⟩ := hF.x_xi Ya hYa
  have hz := mem_zfns L
  have hl0 : Commute (fw.x Ya) (io (L.l0 Y)) := by
    rw [embed_lowering_constant]
    exact (hF.x_nab Ya).neg_right.sub_right (((Commute.one_right _).smul_right _).mul_right
      ((hF.x_fn Ya _ hz.2.2.1).mul_right (hF.x_fn Ya _ hz.2.2.2.2.2)))
  have hk : Commute (fw.x Ya) (Fr.kapL L) := by
    unfold Fr.kapL io
    rw [map_mul, map_mul]
    exact ((hF.x_fn Ya _ hz.2.2.1).mul_right (hF.x_fn Ya _ hz.2.1)).mul_right (hF.x_fn Ya _ hz.2.2.2.2.2)
  have e1 : fw.xi Ya * io (L.l0 Y) * fw.x Ya = io (L.l0 Y) := by
    rw [mul_assoc, ← hl0.eq, ← mul_assoc, h2, one_mul]
  have e2 : fw.xi Ya * Fr.kapL L = Fr.kapL L * fw.xi Ya := by
    calc fw.xi Ya * Fr.kapL L = fw.xi Ya * (Fr.kapL L * fw.x Ya) * fw.xi Ya := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
      _ = fw.xi Ya * fw.x Ya * Fr.kapL L * fw.xi Ya := by rw [← hk.eq]; simp only [mul_assoc]
      _ = Fr.kapL L * fw.xi Ya := by rw [h2, one_mul]
  unfold Formalism.FourierDecayAlt.Fr.FrameData.l
  rw [mul_add, add_mul, e1]
  congr 1
  rw [← mul_assoc (fw.xi Ya) (Fr.kapL L) (fw.ee Y), e2]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P5.TwistedTransfer
