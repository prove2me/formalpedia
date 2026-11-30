-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_top_of_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:20.011749+00:00
-- url     : https://prove2.me/submissions/e9239f93-0192-4fc6-b119-b011f4495f25

import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Theorems.hex_02.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBI_dH_app
import Theorems.hex_3c.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_isLocPt_app
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_b5.hex_ef.Thm_Formalism_FourierDecayAlt_P_Topx1_act_mul
import Theorems.hex_2e.hex_80.Thm_Formalism_FourierDecayAlt_P_Topx1_dH_nil
import Theorems.hex_30.hex_d4.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_proj
import Theorems.hex_96.hex_33.Thm_Formalism_FourierDecayAlt_P_Topx1_hsInner_sum_smul_left
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HeadTopOfCorr := by
  intro hC Wp Wq _ _ _ _ _ _ P p F w h h' hh hh' X μ L st Cb Φ Φ' hD hdd hF hcut hΦ hΦ' x hx
  obtain ⟨τ, E', hτ, hint, hidem, hsa, hex, hd, hV⟩ := hC Wp Wq P p F w X μ L st Cb hD hdd hF hcut x hx
  set ζ := Q.zetaL P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Fin.last _) x.2 with hζdef
  have hζ : ζ ≠ 0 := by
    have hG : 0 < Complex.normSq ζ - Tz P.k (P.r - P.r) (p.T.bs P.r).z * Tz P.k (P.r - P.r) (p.T.bs P.r).z' :=
      hx.2.2
    intro h0
    have hT := (p.T.bs P.r).T_pos
    have hT' := (p.T.bs P.r).T'_pos
    rw [h0, map_zero] at hG
    nlinarith [mul_pos hT hT']
  have hp := PBI.isLocPt_app h P.r hh ζ hζ
  have hq := PBI.isLocPt_app h' P.r hh' ζ hζ
  set y := P5.act (Fr.ofWord L st (D.positionted w)).F Φ with hy
  set y' := P5.act (Fr.ofWord L st (D.positionted w)).F Φ' with hy'
  have hVp : ∀ e, D.vecV p.T.base p.ν' p.m₀ (p.Θ.Θ w e F) (h ++ [(1, ζ)]) =
      τ ((y e : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2) := hV h hh Φ hΦ
  have hVq : ∀ e, D.vecV p.T.base p.ν' p.m₀ (p.Θ.Θ w e F) (h' ++ [(1, ζ)]) =
      τ ((y' e : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2) := hV h' hh' Φ' hΦ'
  have hLHS : P5.topDens L st (D.positionted w) Φ Φ' x.1 x.2 = ∑ e, ∑ ρ : M.Ty P,
      ((Top.dH P p.l0 (Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z') w (h ++ [(1, ζ)]) e ρ ^ 2 : ℝ) : ℂ) *
        B.hsInner ((E' ρ).comp ((y e : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2))
          ((y' e : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2) := by
    unfold P5.topDens
    refine Finset.sum_congr rfl fun e _ => ?_
    have hm := Formalism.FourierDecayAlt.P.Topx1.act_mul ((Fr.ofWord L st (D.positionted w)).d L) (Fr.ofWord L st (D.positionted w)).F Φ
    rw [hm, ← hy, hd h hh y e, Formalism.FourierDecayAlt.P.Topx1.hsInner_sum_smul_left]
  unfold KB.Pl.RR D.RRplace
  rw [dif_pos ⟨hp, hq⟩, dif_neg (by omega), if_pos rfl, hLHS]
  by_cases hw : w = []
  · subst hw
    rw [if_pos rfl]
    haveI : Subsingleton (Wd.Ix (Fin ([] : List C.Letter).length)) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
    set e0 : Wd.Ix (Fin ([] : List C.Letter).length) := fun i => Fin.elim0 i
    rw [Finset.sum_eq_single e0 (fun b _ hb => absurd (Subsingleton.elim b e0) hb) (fun h => absurd (Finset.mem_univ e0) h)]
    have h1 := hVp e0
    have h2 := hVq e0
    rw [p.Θ.nil] at h1 h2
    rw [h1, h2, hτ]
    simp only [Formalism.FourierDecayAlt.P.Topx1.dH_nil, one_pow, Complex.ofReal_one, one_mul]
    have hs1 := Formalism.FourierDecayAlt.P.Topx1.hsInner_sum_smul_left (Finset.univ : Finset (M.Ty P)) (fun _ => (1 : ℂ))
      (fun ρ => (E' ρ).comp ((y e0 : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2))
      ((y' e0 : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2)
    simp only [one_smul, one_mul] at hs1
    rw [← hs1, hex y e0]
  · rw [if_neg hw]
    unfold Top.topOf
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hVp e, hVq e, hint, hint, hτ,
      Formalism.FourierDecayAlt.P.Topx1.hsInner_proj (E' ρ) (hidem ρ) (hsa ρ),
      PBI.dH_app P p.l0 _ w ζ h' h hh' hh e ρ]
    push_cast
    ring
end Formalism.FourierDecayAlt.P
