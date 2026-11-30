-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.line_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:46:51.232001+00:00
-- url     : https://prove2.me/submissions/08e2e9a7-2cd2-4987-9404-92cdef8eca40

import Definitions.hex_ea.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LeviFinsetSum
import Definitions.hex_63.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LeviLogfk
import Theorems.hex_19.hex_41.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_fk_zero
import Theorems.hex_74.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_cd_logfk
import Theorems.hex_50.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_levi_logfk
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_7f.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_contDiff_fY
import Theorems.hex_f0.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_det_lead_ne
import Theorems.hex_d9.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_dmin_line_norm
import Theorems.hex_77.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_levi_affine
import Theorems.hex_50.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_levi_finset_sum
import Theorems.hex_48.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_lineL_apply
import Theorems.hex_77.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_neg2log_nfac
import Theorems.hex_06.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_upper_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates ReciprocityTheory.AnForm Filter Topology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {x0 b : Frame X.Ψ r} {z u : V (nd X)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
theorem _root_.solution (hb : b ∈ Bor X.Ψ r) (hgram : ∀ τ, gram τ.1 X.Gm (mat (rmul (cpt X x0 z) b) τ) =
      diagonal fun a : Fin r => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) (la : Wt X.Ψ r) :
    levi (fun v : Fin 1 → ℂ => -2 * Real.log (X.nfac la (cpt X x0 (z + lineL u v)))) 0 (fun _ => 1) =
      ∑ τ, ∑ i : Fin r, (la τ i : ℝ) * (Ck X b z u τ i.succ - Ck X b z u τ i.castSucc) := by
  have hcont : ∀ τ k, ContinuousAt (fk X b z u τ k) 0 := fun τ k =>
    (contDiff_fY _ _ _).continuous.continuousAt
  have hev : ∀ᶠ v in 𝓝 (0 : Fin 1 → ℂ), ∀ τ k, fk X b z u τ k v ≠ 0 := by
    rw [Filter.eventually_all]
    intro τ
    rw [Filter.eventually_all]
    intro k
    exact (hcont τ k).eventually_ne (fk_zero τ k)
  have hBne : ∀ τ (k : Fin (r + 1)), ‖((mat b τ)⁻¹.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
      (Fin.castLE (Nat.le_of_lt_succ k.isLt))).det‖ ^ 2 ≠ 0 := fun τ k =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (det_lead_ne _ (upper_inv _ (hb τ).1 (fun a c h => (hb τ).2 a c h))
      (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hb τ).1) _))
  have hterm : ∀ τ (i : Fin r), (fun v => (la τ i : ℝ) * ((cB X b τ i.succ + Real.log |fk X b z u τ i.succ v|) -
      (cB X b τ i.castSucc + Real.log |fk X b z u τ i.castSucc v|))) =
      fun v => ((la τ i : ℝ) * (cB X b τ i.succ - cB X b τ i.castSucc) +
        (la τ i : ℝ) * Real.log |fk X b z u τ i.succ v|) + (-(la τ i : ℝ)) * Real.log |fk X b z u τ i.castSucc v| := by
    intro τ i; funext v; ring
  have hcdt : ∀ τ (i : Fin r), ContDiffAt ℝ 2 (fun v => (la τ i : ℝ) * ((cB X b τ i.succ +
      Real.log |fk X b z u τ i.succ v|) - (cB X b τ i.castSucc + Real.log |fk X b z u τ i.castSucc v|))) 0 := by
    intro τ i
    rw [hterm]
    exact (contDiffAt_const.add (contDiffAt_const.mul (cd_logfk τ _))).add
      (contDiffAt_const.mul (cd_logfk τ _))
  have hEq : (fun v : Fin 1 → ℂ => -2 * Real.log (X.nfac la (cpt X x0 (z + lineL u v)))) =ᶠ[𝓝 0]
      fun v => ∑ τ, ∑ i : Fin r, (la τ i : ℝ) * ((cB X b τ i.succ + Real.log |fk X b z u τ i.succ v|) -
        (cB X b τ i.castSucc + Real.log |fk X b z u τ i.castSucc v|)) := by
    filter_upwards [hev] with v hv
    have hd : ∀ τ k, dmin X.Gm (cpt X x0 (z + lineL u v)) τ k ≠ 0 := fun τ k => by
      rw [lineL_apply]
      intro h0
      have h1 := dmin_line_norm (u := u) hb hgram v τ k
      rw [h0, norm_zero] at h1
      exact mul_ne_zero (hBne τ k) (abs_ne_zero.2 (hv τ k)) h1.symm
    rw [neg2log_nfac X la _ hd]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => ?_
    rw [lineL_apply, dmin_line_norm (u := u) hb hgram v τ _, dmin_line_norm (u := u) hb hgram v τ _,
      Real.log_mul (hBne _ _) (abs_ne_zero.2 (hv _ _)), Real.log_mul (hBne _ _) (abs_ne_zero.2 (hv _ _))]
    rfl
  rw [levi_congr hEq, levi_finset_sum _ _ _ _ (fun τ _ => ContDiffAt.sum fun i _ => hcdt τ i)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [levi_finset_sum _ _ _ _ (fun i _ => hcdt τ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hterm, levi_add_smul _ (contDiffAt_const.add (contDiffAt_const.mul (cd_logfk τ _))) (cd_logfk τ _),
    levi_affine _ _ _ _ _ (cd_logfk τ _), levi_logfk, levi_logfk]
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
