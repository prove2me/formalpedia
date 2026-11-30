-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SkewHermitianParts.dOp_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:51:31.444974+00:00
-- url     : https://prove2.me/submissions/9332ea84-7cc7-46e3-bd48-d75c53437973

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_0b.hex_4c.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_lie_expand
import Theorems.hex_53.hex_08.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_hpart1_skew
import Theorems.hex_74.hex_cb.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_hpart2_skew
import Theorems.hex_7f.hex_6a.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_inGl_zero
import Theorems.hex_ae.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_dOp_zero
import Theorems.hex_f4.hex_73.Thm_Formalism_FourierDecayAlt_P_QrD_frame_lie
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0e.hex_2d.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpart1_skew
import Theorems.hex_a7.hex_91.Thm_Formalism_FourierDecayAlt_Q_EabLie_hpart2_skew
import Theorems.hex_f7.hex_d7.Thm_QnYLeibnizW_hpart1_skew
import Theorems.hex_39.hex_1b.Thm_QnYLeibnizW_hpart2_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.SkewHermitianParts
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
namespace Formalism.FourierDecayAlt.P.SkewHermitianParts
theorem _root_.solution (hE : EcLie) {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
    {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hzz : herm (Hpk k r) z z ≠ 0) (hπ : IsRepW k r z π)
    (hB : IsFrameOf k r [z] Bs) {S : Submodule ℂ W} (hS : Stab (EB π Bs) S) {X : Mx k r} (hX : InLieW k r z X) :
    ∀ v ∈ S, dOp π X v ∈ S := by
  let Gd : Mx k r → Prop := fun Z => InGlW k r z Z ∧ ∀ v ∈ S, ecOp π Z v ∈ S
  have g0 : Gd 0 := by
    refine ⟨inGl_zero z, fun v _ => ?_⟩
    have h := ((hE W k r z π hπ 0 0 (inGl_zero z) (inGl_zero z)).2.1 0).2
    rw [zero_smul, zero_smul] at h
    rw [h]
    exact S.zero_mem
  have gadd : ∀ Z Z', Gd Z → Gd Z' → Gd (Z + Z') := by
    intro Z Z' h h'
    have e := (hE W k r z π hπ Z Z' h.1 h'.1).1
    refine ⟨e.1, fun v hv => ?_⟩
    rw [e.2]
    exact S.add_mem (h.2 v hv) (h'.2 v hv)
  have gsmul : ∀ (c : ℂ) Z, Gd Z → Gd (c • Z) := by
    intro c Z h
    have e := (hE W k r z π hπ Z Z h.1 h.1).2.1 c
    refine ⟨e.1, fun v hv => ?_⟩
    rw [e.2]
    exact S.smul_mem _ (h.2 v hv)
  have gu : ∀ a b, Gd (unitB (Hpk k r) Bs a b) := fun a b => ⟨frame_lie hB a b, fun v hv => hS a b v hv⟩
  have hsum : Gd (∑ a, ∑ b, herm (Hpk k r) (X *ᵥ Bs b) (Bs a) • unitB (Hpk k r) Bs a b) :=
    Finset.sum_induction _ Gd gadd g0 fun a _ =>
      Finset.sum_induction _ Gd gadd g0 fun b _ => gsmul _ _ (gu a b)
  rw [← lie_expand hz hzz hB hX] at hsum
  have e : ecOp π X = dOp π X := by
    unfold ecOp
    rw [hpart1_skew hX.1.1, hpart2_skew hX.1.1, dOp_zero, smul_zero, add_zero]
  rw [← e]
  exact hsum.2
end Formalism.FourierDecayAlt.P.SkewHermitianParts
