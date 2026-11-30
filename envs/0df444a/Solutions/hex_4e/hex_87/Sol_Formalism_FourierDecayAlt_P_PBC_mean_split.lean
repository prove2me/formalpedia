-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.mean_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:01.046135+00:00
-- url     : https://prove2.me/submissions/fef816fc-970c-4853-871a-db6a63ee71aa

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Theorems.hex_e4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiG_bdd
import Theorems.hex_97.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiRG_bdd
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_PBC_phiG_conj_tendsto
import Theorems.hex_d6.hex_dc.Thm_Formalism_FourierDecayAlt_P_PBC_phiG_split
import Theorems.hex_a6.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBC_phiG_tendsto
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
section
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
private lemma lim_eq_of_tendsto_atInfAll (hL : crystallineComparison.IsMeanInf Λ LIM) {g : Λ → ℂ} (hg : crystallineComparison.Bdd g) {c : ℂ}
    (ht : Tendsto g (comap (fun x : Λ => (x : crystallineComparison.V f)) (crystallineComparison.atInfAll f)) (𝓝 c)) : LIM g = c := by
  obtain ⟨⟨hadd, hsmul, -, hone, -⟩, hinf⟩ := hL
  obtain ⟨B, hB⟩ := hg
  have h1 : crystallineComparison.Bdd (fun _ : Λ => (1 : ℂ)) := ⟨1, fun _ => by simp⟩
  have hc : crystallineComparison.Bdd ((-c) • fun _ : Λ => (1 : ℂ)) := ⟨‖c‖, fun _ => by simp⟩
  have hgc : crystallineComparison.Bdd (g + (-c) • fun _ : Λ => (1 : ℂ)) :=
    ⟨B + ‖c‖, fun x => (norm_add_le _ _).trans (add_le_add (hB x) (by simp))⟩
  have ht' : Tendsto (g + (-c) • fun _ : Λ => (1 : ℂ)) (comap (fun x : Λ => (x : crystallineComparison.V f)) (crystallineComparison.atInfAll f)) (𝓝 0) := by
    have := ht.add_const (-c)
    simp only [add_neg_cancel] at this
    convert this using 1
    funext x; simp
  have h0 := hinf _ hgc ht'
  rw [hadd _ _ ⟨B, hB⟩ hc, hsmul _ _ h1, hone] at h0
  linear_combination h0
end
end
end Formalism.FourierDecayAlt.P.PBC
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (hG : GermData Y U P Q hat) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (hL : crystallineComparison.IsMeanInf Λ LIM)
    (σ : crystallineComparison.V f) :
    LIM (fun x : Λ => phiG Y κ U (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) = Hh Y κ hat σ + A0 Λ LIM Y κ U P Q σ := by
  obtain ⟨CG, hCG⟩ := hG.phiG_bdd κ
  obtain ⟨CR, hCR⟩ := hG.phiRG_bdd κ
  obtain ⟨hadd, hsmul, -, -, -⟩ := hL.1
  have bR : crystallineComparison.Bdd (fun x : Λ => phiRG Y κ U P Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) := ⟨CR, fun _ => hCR _ _⟩
  have bP : crystallineComparison.Bdd (fun x : Λ => phiG Y κ P (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) := ⟨CG, fun _ => (hCG _ _).2.1⟩
  have bPc : crystallineComparison.Bdd (fun x : Λ => conj (phiG Y κ P ((x : crystallineComparison.V f) + σ) (x : crystallineComparison.V f))) :=
    ⟨CG, fun _ => by rw [Complex.norm_conj]; exact (hCG _ _).2.1⟩
  have bQ : crystallineComparison.Bdd (fun x : Λ => phiG Y κ Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) := ⟨CG, fun _ => (hCG _ _).2.2⟩
  have badd : ∀ {g h : Λ → ℂ}, crystallineComparison.Bdd g → crystallineComparison.Bdd h → crystallineComparison.Bdd (g + h) := by
    rintro g h ⟨B1, h1⟩ ⟨B2, h2⟩
    exact ⟨B1 + B2, fun x => (norm_add_le _ _).trans (add_le_add (h1 x) (h2 x))⟩
  have bQ' : crystallineComparison.Bdd ((-1 : ℂ) • fun x : Λ => phiG Y κ Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) := by
    obtain ⟨B, hB⟩ := bQ; exact ⟨B, fun x => by simpa using hB x⟩
  have hsplit : (fun x : Λ => phiG Y κ U (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) =
      (fun x : Λ => phiRG Y κ U P Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) +
        (fun x : Λ => phiG Y κ P (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) +
        (fun x : Λ => conj (phiG Y κ P ((x : crystallineComparison.V f) + σ) (x : crystallineComparison.V f))) +
        (-1 : ℂ) • (fun x : Λ => phiG Y κ Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + σ)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [phiG_split Y κ U P Q]; ring
  have lP := lim_eq_of_tendsto_atInfAll Λ LIM hL bP ((phiG_tendsto Y κ P hat hG.limP σ).comp tendsto_comap)
  have lPc := lim_eq_of_tendsto_atInfAll Λ LIM hL bPc ((phiG_conj_tendsto Y κ hκ P hat hG.limPc σ).comp tendsto_comap)
  have lQ := lim_eq_of_tendsto_atInfAll Λ LIM hL bQ ((phiG_tendsto Y κ Q hat hG.limQ σ).comp tendsto_comap)
  rw [hsplit, hadd _ _ (badd (badd bR bP) bPc) bQ', hadd _ _ (badd bR bP) bPc, hadd _ _ bR bP, hsmul _ _ bQ,
    lP, lPc, lQ]
  simp only [A0]
  ring
end Formalism.FourierDecayAlt.P.PBC
