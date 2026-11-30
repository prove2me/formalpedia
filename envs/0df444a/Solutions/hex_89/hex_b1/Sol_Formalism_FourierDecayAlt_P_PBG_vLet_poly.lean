-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.vLet_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:12:28.655348+00:00
-- url     : https://prove2.me/submissions/35f33a02-bb58-48e2-91e3-3afa290cf857

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_55.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieDecompositionLocal
import Definitions.hex_83.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermIdentity
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Theorems.hex_c3.hex_f5.Thm_Formalism_FourierDecayAlt_P_PBG_polyRepN_smul
import Theorems.hex_a2.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBG_polyRepN_mono
import Theorems.hex_da.hex_38.Thm_Formalism_FourierDecayAlt_P_PBG_polyRepN_shift
import Theorems.hex_5e.hex_d7.Thm_Formalism_FourierDecayAlt_P_PBG_poly_AAop
import Theorems.hex_f8.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBG_poly_AAvop
import Theorems.hex_5b.hex_a4.Thm_Formalism_FourierDecayAlt_P_PBG_det_upper_minor_eq_minor
import Theorems.hex_ef.hex_0a.Thm_Formalism_FourierDecayAlt_P_PBG_det_lower_minor_eq_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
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
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion Formalism.FourierDecayAlt.P.LieDecompositionLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Classical
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {j : ℕ} (hj : j ≤ r) (z z' : Fin (2 * r + k + 1) → ℂ) (G : B.Mat k r → E) (g₀ : B.Mat k r)
    (hg₀ : g₀ ∈ GV k r) (hD : Dmin k r z z' g₀ ⟨j, by omega⟩ ≠ 0) (hG : Loc (⊤ : ℕ∞) G g₀) (b : Bool) (e : Fin 2) :
    ∃ c : Fin (j + 1) → E, c (Fin.last j) = (if e = 0 then G g₀ else 0) ∧
      ∀ Y : ℝ, D.vLet k r z z' j hj (b, Y) e G g₀ = ∑ l : Fin (j + 1), ((Y : ℂ) ^ (l : ℕ)) • c l := by
  obtain ⟨U, f', hU, hgU, hf', he⟩ := hG
  have hW : G ∈ Wsm (E := E) U := fun g hg hgG => ⟨U, f', hU, hg, hf', he⟩
  set Gw : Wsm (E := E) U := ⟨G, hW⟩ with hGw
  by_cases h10 : e = 1 ∧ j = 0
  · refine ⟨fun _ => 0, ?_, fun Y => ?_⟩
    · rw [if_neg (by rw [h10.1]; decide)]
    · simp [D.vLet, if_pos h10]
  have hej : (e : ℕ) ≤ j := by
    rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with h | h <;> subst h <;> simp <;> omega
  have htop : ∀ (x : E), (if j - (e : ℕ) = j then x else 0) = (if e = 0 then x else 0) := by
    intro x
    rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with h | h <;> subst h
    · simp
    · have : j ≠ 0 := fun h0 => h10 ⟨rfl, h0⟩
      rw [if_neg (by simp; omega), if_neg (by decide)]
  cases b
  ·
    have P := polyRepN_mono (Nat.sub_le j e) (polyRepN_smul (polyRepN_shift
      (poly_AAvop U hU (j - e) (by omega) Gw g₀ hgU hg₀) (-(((2 * r + k : ℕ) : ℂ) / 2)))
      (starRingEnd ℂ (Dmin k r z z' g₀ ⟨j, by omega⟩))⁻¹)
    obtain ⟨c, hc, hf⟩ := P
    refine ⟨fun l : Fin (j + 1) => c l.val, ?_, fun Y => ?_⟩
    · simp only [Fin.val_last]
      rw [hc, htop]
      split_ifs with he0
      · subst he0
        have e2 : Dmin k r z z' g₀ ⟨j - ((0 : Fin 2) : ℕ), by omega⟩ = Dmin k r z z' g₀ ⟨j, by omega⟩ := rfl
        rw [det_lower_minor_eq_conj z z' g₀ hg₀, smul_smul, e2, inv_mul_cancel₀ ((map_ne_zero _).2 hD), one_smul]
      · rfl
    · simp only [D.vLet]
      rw [if_neg h10, if_neg (by simp)]
      have := hf (Y : ℂ)
      simp only at this
      rw [← sub_eq_add_neg] at this
      rw [this, Fin.sum_univ_eq_sum_range (fun l => ((Y : ℂ) ^ l) • c l)]
  ·
    have P := polyRepN_mono (Nat.sub_le j e) (polyRepN_smul (polyRepN_shift
      (poly_AAop U hU (j - e) (by omega) Gw g₀ hgU hg₀) (((2 * r + k : ℕ) : ℂ) / 2))
      (Dmin k r z z' g₀ ⟨j, by omega⟩)⁻¹)
    obtain ⟨c, hc, hf⟩ := P
    refine ⟨fun l : Fin (j + 1) => c l.val, ?_, fun Y => ?_⟩
    · simp only [Fin.val_last]
      rw [hc, htop]
      split_ifs with he0
      · subst he0
        have e2 : Dmin k r z z' g₀ ⟨j - ((0 : Fin 2) : ℕ), by omega⟩ = Dmin k r z z' g₀ ⟨j, by omega⟩ := rfl
        rw [det_upper_minor_eq_minor z z' g₀, smul_smul, e2, inv_mul_cancel₀ hD, one_smul]
      · rfl
    · simp only [D.vLet]
      rw [if_neg h10, if_pos (by simp)]
      have := hf (Y : ℂ)
      simp only at this
      rw [this, Fin.sum_univ_eq_sum_range (fun l => ((Y : ℂ) ^ l) • c l)]
end Formalism.FourierDecayAlt.P.PBG
