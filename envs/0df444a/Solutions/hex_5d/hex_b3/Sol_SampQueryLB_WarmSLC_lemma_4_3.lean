-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-14T15:43:00.205173+00:00
-- url     : https://prove2.me/submissions/4d35458f-a10f-4afd-946a-deb6cafddaf5

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

/-!
# Lemma 4.3 — linear representation of the fields

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.3.

The proof follows the paper. On the open set where every participating block `x_j`, `j ≥ i`, is
nonzero, `C_i(x) ψ_i(x)^{⊗p}` is a composition of smooth maps; near any other point one factor
`χ(‖x_j‖/√n)` of `C_i` vanishes identically, so the feature is `0` there. Hence `Φ_{i,p}` and
`Φ_i = Σ_p Φ_{i,p}` are `C^∞`. Identity (27) is the definition of `F^Ξ_{i,p}` read off block
`(i, p)` of the coefficient space, its level form is the sum over `p`, and the derivative formula
follows by differentiating the level form, since `Ξ` does not depend on `x`.
-/

namespace SampQueryLB.WarmSLC.LinearRep

open SampQueryLB.WarmSLC

/-! ## The fixed smooth functions -/

/-- `ϱ` is Mathlib's `expNegInvGlue`. -/
theorem bumpRho_eq : bumpRho = expNegInvGlue := by
  funext t
  unfold bumpRho expNegInvGlue
  by_cases ht : 0 < t
  · rw [if_pos ht, if_neg (not_le.2 ht), neg_div, one_div]
  · rw [if_neg ht, if_pos (not_lt.1 ht)]

theorem contDiff_bumpRho : ContDiff ℝ ∞ bumpRho := by
  rw [bumpRho_eq]
  exact expNegInvGlue.contDiff

theorem bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  rw [bumpRho_eq]
  exact expNegInvGlue.nonneg t

theorem bumpRho_pos {t : ℝ} (ht : 0 < t) : 0 < bumpRho t := by
  rw [bumpRho_eq]
  exact expNegInvGlue.pos_of_pos ht

theorem bumpRho_of_nonpos {t : ℝ} (ht : t ≤ 0) : bumpRho t = 0 := by
  rw [bumpRho_eq]
  exact expNegInvGlue.zero_of_nonpos ht

/-- The radial cutoff `χ` is smooth on the whole line: its two denominators never vanish. -/
theorem contDiff_chiCut : ContDiff ℝ ∞ chiCut := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => bumpRho (r - 0.65)) :=
    contDiff_bumpRho.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ => bumpRho (0.7 - r)) :=
    contDiff_bumpRho.comp (contDiff_const.sub contDiff_id)
  have h3 : ContDiff ℝ ∞ (fun r : ℝ => bumpRho (1 - r)) :=
    contDiff_bumpRho.comp (contDiff_const.sub contDiff_id)
  have h4 : ContDiff ℝ ∞ (fun r : ℝ => bumpRho (r - 0.95)) :=
    contDiff_bumpRho.comp (contDiff_id.sub contDiff_const)
  have hd1 : ∀ r : ℝ, bumpRho (r - 0.65) + bumpRho (0.7 - r) ≠ 0 := by
    intro r
    rcases lt_or_ge (0.65 : ℝ) r with h | h
    · have ha := bumpRho_pos (t := r - 0.65) (by linarith)
      have hb := bumpRho_nonneg (0.7 - r)
      linarith
    · have ha := bumpRho_pos (t := 0.7 - r) (by linarith)
      have hb := bumpRho_nonneg (r - 0.65)
      linarith
  have hd2 : ∀ r : ℝ, bumpRho (1 - r) + bumpRho (r - 0.95) ≠ 0 := by
    intro r
    rcases lt_or_ge r (1 : ℝ) with h | h
    · have ha := bumpRho_pos (t := 1 - r) (by linarith)
      have hb := bumpRho_nonneg (r - 0.95)
      linarith
    · have ha := bumpRho_pos (t := r - 0.95) (by linarith)
      have hb := bumpRho_nonneg (1 - r)
      linarith
  exact (h1.div (h1.add h2) hd1).mul (h3.div (h3.add h4) hd2)

/-- `χ` vanishes on `(-∞, 0.65]`. -/
theorem chiCut_eq_zero {r : ℝ} (hr : r ≤ 0.65) : chiCut r = 0 := by
  unfold chiCut
  rw [bumpRho_of_nonpos (by linarith : r - 0.65 ≤ 0), zero_div, zero_mul]

/-! ## Blocks, cutoffs and directions -/

/-- The block map `x ↦ x_j` is smooth (it is a coordinate projection). -/
theorem contDiff_blk {n : ℕ} (j : Lvl n) :
    ContDiff ℝ ∞ (fun x : Point (dn n) => blk x j) := by
  have hcoord : ∀ k : Fin (dn n), ContDiff ℝ ∞ (fun x : Point (dn n) => x k) :=
    fun k => contDiff_euclidean.1 contDiff_id k
  rw [contDiff_euclidean]
  intro a
  exact hcoord (finProdFinEquiv (j, a))

/-- Near a point whose block `j` vanishes, the factor `χ(‖x_j‖/√n)` is identically `0`. -/
theorem eventually_chi_zero {n : ℕ} (j : Lvl n) {x₀ : Point (dn n)} (h0 : blk x₀ j = 0) :
    ∀ᶠ y in 𝓝 x₀, chiCut (‖blk y j‖ / Real.sqrt n) = 0 := by
  have hc : Continuous (fun y : Point (dn n) => ‖blk y j‖ / Real.sqrt n) :=
    ((contDiff_blk j).continuous.norm).div_const _
  have hlt : ‖blk x₀ j‖ / Real.sqrt n < 0.65 := by
    rw [h0, norm_zero, zero_div]
    norm_num
  filter_upwards [(hc.tendsto x₀).eventually (gt_mem_nhds hlt)] with y hy
  exact chiCut_eq_zero hy.le

/-- Each factor `x ↦ χ(‖x_j‖/√n)` of the radial cutoff is globally smooth. -/
theorem contDiff_chi_blk {n : ℕ} (j : Lvl n) :
    ContDiff ℝ ∞ (fun x : Point (dn n) => chiCut (‖blk x j‖ / Real.sqrt n)) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases h0 : blk x₀ j = 0
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_chi_zero j h0)
  · exact contDiff_chiCut.contDiffAt.comp x₀
      (((contDiff_blk j).contDiffAt.norm ℝ h0).div_const _)

/-- The radial cutoff `C_i` is globally smooth. -/
theorem contDiff_Ccut {n : ℕ} (i : Lvl n) :
    ContDiff ℝ ∞ (fun x : Point (dn n) => Ccut i x) := by
  unfold Ccut
  exact contDiff_prod (fun j _ => contDiff_chi_blk j)

/-- `C_i` vanishes as soon as one of its factors does. -/
theorem Ccut_eq_zero {n : ℕ} {i j : Lvl n} (hij : i ≤ j) {y : Point (dn n)}
    (h : chiCut (‖blk y j‖ / Real.sqrt n) = 0) : Ccut i y = 0 :=
  Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩) h

/-- The direction `x ↦ x_j/‖x_j‖` is smooth at every point whose block `j` is nonzero. -/
theorem contDiffAt_dir {n : ℕ} (j : Lvl n) {x₀ : Point (dn n)} (h0 : blk x₀ j ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Point (dn n) => dir x j) x₀ := by
  unfold dir
  have hb : ContDiffAt ℝ ∞ (fun x : Point (dn n) => blk x j) x₀ := (contDiff_blk j).contDiffAt
  exact ((hb.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hb

/-! ## Smoothness of the features -/

/-- The scalar `C_i(x) · (ψ_i(x)^{⊗q})_ι` is globally smooth: where all blocks `j ≥ i` are nonzero
it is a product of smooth functions, and near any other point `C_i` vanishes identically. -/
theorem contDiff_cut_tensor {n : ℕ} (i : Lvl n) (q : ℕ) (ι : Fin (q * S n i) → Fin n) :
    ContDiff ℝ ∞ (fun x : Point (dn n) => Ccut i x * tensorPow i q (dir x) ι) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hz : ∃ j : Lvl n, i ≤ j ∧ blk x₀ j = 0
  · obtain ⟨j, hij, h0⟩ := hz
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_chi_zero j h0] with y hy
    rw [Ccut_eq_zero hij hy, zero_mul]
  · have hnz : ∀ j : Lvl n, i ≤ j → blk x₀ j ≠ 0 := fun j hij h0 => hz ⟨j, hij, h0⟩
    refine (contDiff_Ccut i).contDiffAt.mul ?_
    unfold tensorPow
    refine contDiffAt_prod (fun m _ => ?_)
    by_cases hlt : (i : ℕ) + slotLevel (KK n) ((m : ℕ) % S n i) < hh n + 1
    · simp only [extendDirs, dif_pos hlt]
      exact contDiffAt_euclidean.1
        (contDiffAt_dir _ (hnz _ (Fin.le_def.2 (Nat.le_add_right _ _)))) (ι m)
    · simp only [extendDirs, dif_neg hlt]
      exact contDiffAt_const

/-- The features `Φ_{i,p}` are globally smooth. -/
theorem contDiff_feat {n : ℕ} (i : Lvl n) (p : Deg n) : ContDiff ℝ ∞ (feat i p) := by
  rw [contDiff_euclidean]
  intro k
  by_cases hk : k.1 = (i, p)
  · have he : (fun x : Point (dn n) => (feat i p x) k) = fun x =>
        (Real.sqrt n * aa n k.1.1 k.1.2) *
          (Ccut k.1.1 x * tensorPow k.1.1 k.1.2.1 (dir x) k.2) := by
      funext x
      show (if k.1 = (i, p) then
          Real.sqrt n * aa n k.1.1 k.1.2 * Ccut k.1.1 x * tensorPow k.1.1 k.1.2.1 (dir x) k.2
        else 0) = _
      rw [if_pos hk]
      ring
    rw [he]
    exact contDiff_const.mul (contDiff_cut_tensor k.1.1 k.1.2.1 k.2)
  · have he : (fun x : Point (dn n) => (feat i p x) k) = fun _ => (0 : ℝ) := by
      funext x
      show (if k.1 = (i, p) then
          Real.sqrt n * aa n k.1.1 k.1.2 * Ccut k.1.1 x * tensorPow k.1.1 k.1.2.1 (dir x) k.2
        else 0) = _
      rw [if_neg hk]
    rw [he]
    exact contDiff_const

/-- The level features `Φ_i = Σ_p Φ_{i,p}` are globally smooth. -/
theorem contDiff_featLevel {n : ℕ} (i : Lvl n) : ContDiff ℝ ∞ (featLevel i) := by
  show ContDiff ℝ ∞ (fun x : Point (dn n) => ∑ p : Deg n, feat i p x)
  exact ContDiff.sum (fun p _ => contDiff_feat i p)

/-! ## The linear representation (27) -/

/-- Identity (27), degree form: `C_i(x) F^Ξ_{i,p}(x_i/‖x_i‖, …) = ⟨Ξ_{i,p}, Φ_{i,p}(x)⟩`. -/
theorem inner_feat {n : ℕ} (Ξ : Coef n) (i : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Ccut i x * angF Ξ i p (dir x) = ⟪Ξ, feat i p x⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sigma, Finset.sum_eq_single (i, p)]
  · unfold angF
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ι _ => ?_)
    show _ = ⟪Ξ ⟨(i, p), ι⟩, (if ((i, p) : Lvl n × Deg n) = (i, p) then
        Real.sqrt n * aa n i p * Ccut i x * tensorPow i p.1 (dir x) ι else 0)⟫
    rw [if_pos rfl, Real.inner_apply]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero (fun ι _ => ?_)
    show ⟪Ξ ⟨b, ι⟩, (if b = (i, p) then
        Real.sqrt n * aa n b.1 b.2 * Ccut b.1 x * tensorPow b.1 b.2.1 (dir x) ι else 0)⟫ = 0
    rw [if_neg hb, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Identity (27), level form: `C_i(x) F^Ξ_i(x_i/‖x_i‖, …) = ⟨Ξ_i, Φ_i(x)⟩`. -/
theorem inner_featLevel {n : ℕ} (Ξ : Coef n) (i : Lvl n) (x : Point (dn n)) :
    Ccut i x * ∑ p : Deg n, angF Ξ i p (dir x) = ⟪Ξ, featLevel i x⟫ := by
  unfold featLevel
  rw [inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => inner_feat Ξ i p x)

/-- The derivative of the field is linear in the coefficients. -/
theorem fderiv_field {n : ℕ} (Ξ : Coef n) (i : Lvl n) (x v : Point (dn n)) :
    fderiv ℝ (fun y : Point (dn n) => Ccut i y * ∑ p : Deg n, angF Ξ i p (dir y)) x v =
      ⟪Ξ, fderiv ℝ (featLevel i) x v⟫ := by
  have hfun : (fun y : Point (dn n) => Ccut i y * ∑ p : Deg n, angF Ξ i p (dir y)) =
      fun y => ⟪Ξ, featLevel i y⟫ := funext (inner_featLevel Ξ i)
  have hd : DifferentiableAt ℝ (featLevel i) x :=
    ((contDiff_featLevel i).differentiable (by simp)).differentiableAt
  rw [hfun, fderiv_inner_apply ℝ (differentiableAt_const Ξ) hd]
  simp

end SampQueryLB.WarmSLC.LinearRep

open SampQueryLB.WarmSLC SampQueryLB.WarmSLC.LinearRep

theorem solution (n : ℕ) (i : Lvl n) :
    (∀ p : Deg n, ContDiff ℝ ∞ (feat i p)) ∧ ContDiff ℝ ∞ (featLevel i) ∧
    ∀ Ξ : Coef n,
      (∀ (p : Deg n) (x : Point (dn n)), Ccut i x * angF Ξ i p (dir x) = ⟪Ξ, feat i p x⟫) ∧
      (∀ x : Point (dn n), Ccut i x * ∑ p : Deg n, angF Ξ i p (dir x) = ⟪Ξ, featLevel i x⟫) ∧
      (∀ x v : Point (dn n),
        fderiv ℝ (fun y : Point (dn n) => Ccut i y * ∑ p : Deg n, angF Ξ i p (dir y)) x v =
          ⟪Ξ, fderiv ℝ (featLevel i) x v⟫) :=
  ⟨contDiff_feat i, contDiff_featLevel i, fun Ξ =>
    ⟨inner_feat Ξ i, inner_featLevel Ξ i, fderiv_field Ξ i⟩⟩
