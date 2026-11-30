-- Prove2me | solution 1 for GlobalTheory.LeviZero.leviV_Lm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:50:28.620161+00:00
-- url     : https://prove2.me/submissions/46bd975b-99a1-4d5c-9e6f-da8dc3edc781

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Theorems.hex_d7.hex_91.Thm_GlobalTheory_LeviZero_sJ_sq
import Theorems.hex_1a.hex_e7.Thm_GlobalTheory_LeviZero_tJ_sq
import Theorems.hex_f5.hex_55.Thm_GlobalTheory_LeviZero_det_jet_sq
import Theorems.hex_79.hex_d6.Thm_GlobalTheory_LeviZero_leviV_log_norm
import Theorems.hex_50.hex_cf.Thm_GlobalTheory_LeviZero_sum_castLE
import Theorems.hex_7e.hex_25.Thm_GlobalTheory_LeviZero_cJ_eq
import Theorems.hex_86.hex_71.Thm_GlobalTheory_LeviZero_jet_nM
import Theorems.hex_d8.hex_ad.Thm_GlobalTheory_LeviZero_jet_conj_nM
import Theorems.hex_94.hex_c3.Thm_GlobalTheory_LeviZero_gram_cpt_apply
import Theorems.hex_f7.hex_1d.Thm_GlobalTheory_LeviZero_sgn_mul_self
import Theorems.hex_ed.hex_46.Thm_GlobalTheory_LeviZero_dmin_cpt_real
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
theorem _root_.solution {x0 : Frame X.Ψ r} (ho : IsOrth X x0) (ξ : Fin (nd X) → ℂ) (τ : X.Ψ)
    (i : Fin (r + 1)) :
    leviV (nd X) (fun z => ((IW.Lm X (cpt X x0 z) τ i : ℝ) : ℂ)) 0 ξ =
      ∑ a : Fin r, ∑ b : Fin r, if (b : ℕ) < i ∧ (i : ℕ) ≤ a then
        ((sgn X.p0 a * sgn X.p0 b * ‖zMat X ξ τ a b‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hi : (i : ℕ) ≤ r := Nat.le_of_lt_succ i.isLt
  set κ : Fin i → Fin r := Fin.castLE hi with hκ
  set ε : Fin r → ℂ := fun a => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ) with hε
  have hεε : ∀ a, ε a * ε a = 1 := fun a => by
    simp only [hε]; rw [← Complex.ofReal_mul, sgn_mul_self]; simp
  set Z := zMat X ξ τ with hZ
  have hZ0 : ∀ a b, a ≤ b → Z a b = 0 := fun a b h => by simp [hZ, zMat, not_lt.2 h]
  have hdet := det_jet_sq sJ_sq tJ_sq (fun a : Fin i => cH (ε (κ a)))
    (fun a => by rw [← map_mul, hεε, map_one])
    (Matrix.of fun a b => cH (Z (κ a) (κ b))) (Matrix.of fun a b => cH (conj (Z (κ a) (κ b))))
    (Matrix.of fun b c => ∑ a, cH (Z a (κ b)) * cH (ε a) * cH (conj (Z a (κ c))))
    (fun a b h => by simp [hZ0 (κ a) (κ b) h]) (fun a b h => by simp [hZ0 (κ a) (κ b) h])
  have hjet : HasJet ξ 0 (fun z => dmin X.Gm (cpt X x0 z) τ i) (Matrix.of fun b c => ∑ a,
      ((if a = κ b then 1 else 0) + sJ * cH (Z a (κ b))) * cH (ε a) *
        ((if a = κ c then 1 else 0) + tJ * cH (conj (Z a (κ c))))).det := by
    unfold dmin lminor
    refine HasJet.det fun b c => ?_
    simp only [Matrix.submatrix_apply, gram_cpt_apply X ho, Matrix.of_apply]
    exact HasJet.sum _ fun a _ =>
      ((jet_nM X ξ τ a _).mul (HasJet.const _)).mul (jet_conj_nM X ξ τ a _)
  have hκi : ∀ b c, κ b = κ c ↔ b = c := fun b c => (Fin.castLE_injective hi).eq_iff
  have hmat : (Matrix.of fun b c => ∑ a,
      ((if a = κ b then 1 else 0) + sJ * cH (Z a (κ b))) * cH (ε a) *
        ((if a = κ c then 1 else 0) + tJ * cH (conj (Z a (κ c))))) =
      Matrix.diagonal (fun a : Fin i => cH (ε (κ a))) +
        sJ • ((Matrix.of fun a b => cH (Z (κ a) (κ b)))ᵀ * Matrix.diagonal (fun a : Fin i => cH (ε (κ a)))) +
        tJ • (Matrix.diagonal (fun a : Fin i => cH (ε (κ a))) *
          Matrix.of fun a b => cH (conj (Z (κ a) (κ b)))) +
        (sJ * tJ) • (Matrix.of fun b c => ∑ a, cH (Z a (κ b)) * cH (ε a) * cH (conj (Z a (κ c)))) := by
    ext1 b c
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.diagonal_apply, smul_eq_mul,
      add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, hκi]
    have e1 : ∑ a, sJ * cH (Z a (κ b)) * cH (ε a) * (tJ * cH (conj (Z a (κ c)))) =
        ∑ a, sJ * tJ * (cH (Z a (κ b)) * cH (ε a) * cH (conj (Z a (κ c)))) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [e1]
    by_cases hbc : b = c
    · subst hbc; simp only [if_true]; ring
    · simp only [if_neg hbc, if_neg (Ne.symm hbc)]; ring
  rw [hmat, hdet] at hjet
  simp only [Matrix.of_apply, ← map_mul, ← map_sum, ← map_sub, ← map_prod] at hjet
  simp only [← cJ_eq] at hjet
  have hee : (∏ a, ε (κ a)) * (∏ a, ε (κ a)) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun a _ => hεε _
  have := leviV_log_norm hee (fun y => dmin_cpt_real X ho y τ i) hjet
  simp only [IW.Lm]
  rw [this, Finset.sum_comm,
    sum_castLE hi (fun b => ε b * (∑ a, Z a b * ε a * conj (Z a b) -
      ∑ a : Fin i, Z (κ a) b * ε (κ a) * conj (Z (κ a) b)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_castLE hi (fun a => Z a b * ε a * conj (Z a b))]
  by_cases hb : (b : ℕ) < i
  · rw [if_pos hb, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (a : ℕ) < i
    · simp [ha, not_le.2 ha]
    · simp only [if_neg ha, hb, not_lt.1 ha, and_self, if_true, hε]
      push_cast
      rw [← Complex.mul_conj']
      ring
  · simp [hb]
end GlobalTheory.LeviZero
