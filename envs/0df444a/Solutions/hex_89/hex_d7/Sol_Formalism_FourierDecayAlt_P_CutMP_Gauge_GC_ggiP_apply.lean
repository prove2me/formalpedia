-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.ggiP_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:51:00.491985+00:00
-- url     : https://prove2.me/submissions/7acb8d4c-4878-47d3-be75-b496eea166b1

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_e1.hex_65.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ev_inv__351291cc1b5a
import Theorems.hex_18.hex_76.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_smZ
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution (f : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    ((show SmQ P.r P.TT from ((MA.DQ P).ggiP P.TT).1 f) : Qp P.r P.TT → ℂ) q =
      ((Complex.normSq q.1.2 : ℂ) - (P.TT : ℂ))⁻¹ * (f : Qp P.r P.TT → ℂ) q := by
  have hsq : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun ζ : ℂ => ((Complex.normSq ζ : ℂ) - (P.TT : ℂ))⁻¹) (Ann P) := by
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ζ : ℂ => star ζ) := by
      first
      | exact contDiff_id.star
      | exact Complex.conjCLE.contDiff
      | simpa using (Complex.conjCLE.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)))
    have h : (fun ζ : ℂ => ((Complex.normSq ζ : ℂ) - (P.TT : ℂ))⁻¹) =
        fun ζ : ℂ => (ζ * star ζ - (P.TT : ℂ))⁻¹ := by
      funext ζ
      rw [← Complex.mul_conj]
      rfl
    rw [h]
    apply ContDiffOn.inv
    · exact ((contDiff_id.mul hs).sub contDiff_const).contDiffOn
    · intro ζ hζ
      rw [show ζ * star ζ = ((Complex.normSq ζ : ℝ) : ℂ) from Complex.mul_conj ζ, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hζ).ne'
  have hval : ∀ q' : Qp P.r P.TT, ((show SmQ P.r P.TT from (MA.DQ P).gg P.TT) : Qp P.r P.TT → ℂ) q' =
      (Complex.normSq q'.1.2 : ℂ) - (P.TT : ℂ) := by
    intro q'
    have e1 : MA.coordE M.vz q'.1 = q'.1.2 := by simp [MA.coordE, MA.zE, M.vz]
    have e2 : MA.coordE M.vzb q'.1 = (starRingEnd ℂ) q'.1.2 := by simp [MA.coordE, MA.zE, M.vzb]
    show MA.coordE M.vz q'.1 * MA.coordE M.vzb q'.1 - (P.TT : ℂ) = _
    rw [e1, e2, Complex.mul_conj]
  have hne : ∀ q' : Qp P.r P.TT, (Complex.normSq q'.1.2 : ℂ) - (P.TT : ℂ) ≠ 0 := by
    intro q'
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr q'.2.2).ne'
  have hu : IsUnit (show SmQ P.r P.TT from (MA.DQ P).gg P.TT) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, smZ P hsq⟩, ?_⟩
    apply Subtype.ext
    funext q'
    show ((show SmQ P.r P.TT from (MA.DQ P).gg P.TT) : Qp P.r P.TT → ℂ) q' *
      ((Complex.normSq q'.1.2 : ℂ) - (P.TT : ℂ))⁻¹ = 1
    rw [hval q']
    exact mul_inv_cancel₀ (hne q')
  show ((Ring.inverse (show SmQ P.r P.TT from (MA.DQ P).gg P.TT) : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q * (f : Qp P.r P.TT → ℂ) q = _
  rw [ev_inv' P _ hu q, hval q]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
