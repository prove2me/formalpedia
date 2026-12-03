-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.letter_minus_component_one_eq_smul_component_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:57.716446+00:00
-- url     : https://prove2.me/submissions/4ad5ef4c-8468-4417-b4e7-18734dde96b6

import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity
import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Theorems.hex_19.hex_a8.Thm_Formalism_FourierDecayAlt_P_PBG_level_zero_derivation_relation
import Theorems.hex_af.hex_99.Thm_Formalism_FourierDecayAlt_P_PBG_La_rule
import Theorems.hex_b3.hex_22.Thm_Formalism_FourierDecayAlt_P_PBG_La_AAv
import Theorems.hex_92.hex_15.Thm_Formalism_FourierDecayAlt_P_PBG_letter_minus_component_one
import Theorems.hex_10.hex_6e.Thm_Formalism_FourierDecayAlt_P_PBG_letter_minus_component_zero
import Theorems.hex_1c.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBG_dmin_nf
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_d0.hex_22.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_second_expansion_identity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val



set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (i0 s : ℕ) (hs : 1 ≤ s) (hj : i0 + s ≤ r)
    (hh : Matrix (Fin i0) (Fin i0) ℂ) (τ : ℂ) (hdet : hh.det ≠ 0) (hτ : τ ≠ 0) (x₁ : Q.Mx k r)
    (hx₁ : x₁ ∈ Q.Glev k r 0 ∩ D) (hxG : x₁ ∈ B.GV k r)
    (hnf : ∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < i0 + s →
      xi0 x₁ a p = if p.val < i0 + s then C3.Zb i0 s hh τ a.val p.val else 0)
    (hnfy : ∀ (a : Fin r) (p : Fin (2 * r + k + 1)), a.val < i0 + s →
      y0 x₁ a p = if r + k < p.val ∧ 2 * r + k - p.val < i0 + s then star (C3.Zb i0 s hh τ a.val (2 * r + k - p.val))
        else 0)
    (K : Q.Mx k r → E) (hK : Q.SmoothLev k r 0 D K)
    (hR : ∀ g ∈ Q.Glev k r 0 ∩ D, ∀ p q, C3.InNp k r p q → Q.EH k r p q K g = C3.dpsiP k r z' p q • K g) (Y : ℝ) :
    Formalism.FourierDecayAlt.D.vLet k r z z' (i0 + s) hj (false, Y) 1 K x₁ =
      ((-1 : ℂ) ^ (s - 1) * (conj τ)⁻¹) • Formalism.FourierDecayAlt.D.vLet k r z z' i0 (by omega) (false, Y) 0 K x₁ := by
  have hE := Formalism.FourierDecayAlt.P.SignAntidiagonal.second_expansion_identity (Module.End ℂ (VS k r 0 D E)) E k r z' (E0 hD) (La hD K hK x₁)
    (y0 x₁) i0 s hh τ ((Y : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2) hs hj (level_zero_derivation_relation hD) (La_rule hD z' K hK hR x₁) hdet hτ hnfy
  rw [La_AAv hD K hK x₁ hx₁, La_AAv hD K hK x₁ hx₁] at hE
  rw [← dmin_nf z z' x₁ i0 s hh τ hj hnf (i0 + s) le_rfl, ← dmin_nf z z' x₁ i0 s hh τ hj hnf i0 (by omega)] at hE
  rw [letter_minus_component_one z z' (i0 + s) hj (by omega), letter_minus_component_zero z z' i0 (by omega), smul_smul]
  rw [smul_smul] at hE
  simp only [starRingEnd_apply]
  exact hE
end Formalism.FourierDecayAlt.P.PBG
