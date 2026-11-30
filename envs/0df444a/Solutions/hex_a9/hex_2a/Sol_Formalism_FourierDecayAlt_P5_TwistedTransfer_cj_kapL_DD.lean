-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.TwistedTransfer.cj_kapL_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:47.189135+00:00
-- url     : https://prove2.me/submissions/c411fd56-0eb5-420d-8d17-c53f8897a88b

import Definitions.hex_af.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwist
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Theorems.hex_db.hex_3e.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_lowering_constant_sub
import Theorems.hex_7f.hex_1c.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_lowering_constant_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
namespace TwistedTransfer
section Frame
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
private theorem cj_eq_self_of_commute {f fi : A} (h2 : fi * f = 1) (x : SlopeTestRemainingChoices S A) (hx : Commute (io f : SlopeTestRemainingChoices S A) x) :
    cj f fi x = x := by
  have hfi : (io fi : SlopeTestRemainingChoices S A) * io f = 1 := by
    unfold io; rw [← map_mul (Matrix.scalar (Ix S)), h2, map_one]
  unfold cj
  rw [mul_assoc, ← hx.eq, ← mul_assoc, hfi, one_mul]
private theorem cj_smul' (f fi : A) (c : ℂ) (x : SlopeTestRemainingChoices S A) : cj f fi (c • x) = c • cj f fi x := by
  unfold cj; rw [mul_smul_comm, smul_mul_assoc]
private theorem cj_sub' (f fi : A) (x y : SlopeTestRemainingChoices S A) : cj f fi (x - y) = cj f fi x - cj f fi y := by
  unfold cj; rw [mul_sub, sub_mul]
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
variable (hW : WaveHyp L st f fi s) (fw : Fr.FrameData S A) (hF : Fr.IsFrame L fw)
  (ihx : ∀ Y, Commute (io f : SlopeTestRemainingChoices S A) (fw.x Y)) (ihl : ∀ Y ∈ fw.inv, Tw f fi s (fw.l L Y))
include hW hF ihx ihl
namespace Formalism.FourierDecayAlt.P5.TwistedTransfer
theorem _root_.solution : ∀ Y ∈ fw.inv, ∀ Y' ∈ fw.inv,
    cj f fi (Fr.kapL L * fw.DD Y Y') = Fr.kapL L * fw.DD Y Y' := by
  intro Y hY Y' hY'
  have hl : cj f fi (fw.l L Y) = fw.l L Y - s • (1 : SlopeTestRemainingChoices S A) := ihl Y hY
  have hl' : cj f fi (fw.l L Y') = fw.l L Y' - s • (1 : SlopeTestRemainingChoices S A) := ihl Y' hY'
  have hio : (io (L.l0 Y - L.l0 Y') : SlopeTestRemainingChoices S A) = io (L.l0 Y) - io (L.l0 Y') := map_sub (Matrix.scalar (Ix S)) _ _
  have e : Fr.kapL L * fw.DD Y Y' = (Y - Y')⁻¹ • (fw.l L Y - fw.l L Y' - io (L.l0 Y - L.l0 Y')) := by
    unfold Formalism.FourierDecayAlt.Fr.FrameData.DD Formalism.FourierDecayAlt.Fr.FrameData.l
    rw [mul_smul_comm, mul_sub, hio]
    congr 1
    abel
  have hc : Commute (io f : SlopeTestRemainingChoices S A) (io (L.l0 Y - L.l0 Y')) := (hW.lowering_constant_sub Y Y').map (Matrix.scalar (Ix S))
  rw [e, cj_smul', cj_sub', cj_sub', hl, hl', cj_eq_self_of_commute hW.fi_f _ hc]
  congr 1
  abel
end Formalism.FourierDecayAlt.P5.TwistedTransfer
