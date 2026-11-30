-- Prove2me | solution 1 for GlobalTheory.LeviZero.levi_phla_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:02:45.451205+00:00
-- url     : https://prove2.me/submissions/c24a1e8a-e89c-4f49-976b-ac99c3484571

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Theorems.hex_02.hex_bf.Thm_P2M_GlobalTheory_LeviZero_leviV_sum__12cf4af592ec
import Theorems.hex_32.hex_45.Thm_P2M_GlobalTheory_LeviZero_leviV_const_mul__618151477cc4
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_LeviZero_leviV_Lm
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_c7.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_Lm_cpt_cdAt
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_11.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_phla_cpt_eventually
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_3f.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_leviV_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.LeviZero
open Filter
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.LeviZero
theorem _root_.solution (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (x : Frame X.Ψ r) (ho : IsOrth X x)
    (ξ : Fin (nd X) → ℂ) :
    leviM X (phla X la) x 0 ξ = ∑ e : Ent X, sgn X.p0 e.2.1.1 * sgn X.p0 e.2.1.2 *
      ((la e.1 e.2.1.2 : ℝ) - (la e.1 e.2.1.1 : ℝ)) * ‖ξ (Fintype.equivFin (Ent X) e)‖ ^ 2 := by
  have h0 := IW.zero_mem_OmF X x ho
  have hcd : ∀ τ i, ContDiffAt ℝ 2 (fun z => ((IW.Lm X (cpt X x z) τ i : ℝ) : ℂ)) 0 := fun τ i =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((IW.Lm_cpt_cdAt X x h0 τ i).of_le HE.two_le_inf)
  have hev : (fun w => ((phla X la (cpt X x w) : ℝ) : ℂ)) =ᶠ[𝓝 0]
      fun w => ∑ τ, ∑ i : Fin r, ((la τ i : ℂ) * ((IW.Lm X (cpt X x w) τ i.succ : ℝ) : ℂ) +
        (-(la τ i : ℂ)) * ((IW.Lm X (cpt X x w) τ i.castSucc : ℝ) : ℂ)) := by
    filter_upwards [IW.phla_cpt_eventually X x h0 la] with w hw
    rw [hw]
    push_cast
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => by ring
  have hc1 : ∀ τ (c : ℂ) i, ContDiffAt ℝ 2 (fun z => c * ((IW.Lm X (cpt X x z) τ i : ℝ) : ℂ)) 0 :=
    fun τ c i => contDiffAt_const.mul (hcd τ i)
  unfold leviM
  rw [leviV_congr hev, leviV_sum' _ fun τ _ => ContDiffAt.sum fun i _ => (hc1 _ _ _).add (hc1 _ _ _),
    Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [leviV_sum' _ fun i _ => (hc1 _ _ _).add (hc1 _ _ _)]
  simp only [leviV_add' (hc1 _ _ _) (hc1 _ _ _), leviV_const_mul' _ (hcd _ _), leviV_Lm X ho]
  set w : Fin r → Fin r → ℝ := fun a b => sgn X.p0 a * sgn X.p0 b * ‖zMat X ξ τ a b‖ ^ 2 with hw
  have hR : ∑ y : {p : Fin r × Fin r // p.2 < p.1}, sgn X.p0 y.1.1 * sgn X.p0 y.1.2 *
      ((la τ y.1.2 : ℝ) - (la τ y.1.1 : ℝ)) * ‖ξ (Fintype.equivFin (Ent X) (τ, y))‖ ^ 2 =
      ∑ a : Fin r, ∑ b : Fin r, if b < a then ((la τ b : ℝ) - (la τ a : ℝ)) * w a b else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun a b : Fin r =>
      if b < a then ((la τ b : ℝ) - (la τ a : ℝ)) * w a b else 0), ← Finset.sum_filter,
      Finset.sum_subtype (p := fun p : Fin r × Fin r => p.2 < p.1) _ (by simp)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hw, zMat, dif_pos y.2]
    ring
  rw [hR]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hba : b < a
  · have hi : ∀ i : Fin r,
        ((la τ i : ℂ) * (if (b : ℕ) < i.succ ∧ (i.succ : ℕ) ≤ a then ((w a b : ℝ) : ℂ) else 0) +
          (-(la τ i : ℂ)) * (if (b : ℕ) < i.castSucc ∧ (i.castSucc : ℕ) ≤ a then ((w a b : ℝ) : ℂ) else 0)) =
        (if i = b then (la τ i : ℂ) * (w a b : ℝ) else 0) -
          (if i = a then (la τ i : ℂ) * (w a b : ℝ) else 0) := by
      intro i
      have hba' : (b : ℕ) < a := hba
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    simp only [hw] at hi
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_sub_distrib, if_pos hba]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← sub_mul, hw]
    norm_cast
  · simp [hba, zMat]
end GlobalTheory.LeviZero
