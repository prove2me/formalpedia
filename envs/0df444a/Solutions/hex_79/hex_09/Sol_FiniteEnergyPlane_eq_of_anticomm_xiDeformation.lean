-- Prove2me | solution 1 for FiniteEnergyPlane.eq_of_anticomm_xiDeformation
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T11:53:21.578303+00:00
-- url     : https://prove2.me/submissions/51af503a-aeaa-48fb-a8ab-89635c81c9a8

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_c9.hex_e1.Thm_FiniteEnergyPlane_omega0_smul_eq_sub_of_isInXi
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Metric Filter Topology
open scoped ContDiff

/-! Linear algebra of `ξ` on `V 1`: the two-dimensional identity, a smooth nowhere-vanishing section,
and a smooth antilinear involution of `ξ`. -/


namespace FiniteEnergyPlane

/-! ### `ω₀` on `V 1` in coordinates -/

lemma pfx_omega0 (u v : V 1) :
    omega0 u v = -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3 := by
  unfold omega0 dot j0
  simp [Fin.sum_univ_four]
  ring

lemma pfx_om_add_left (u u' v : V 1) : omega0 (u + u') v = omega0 u v + omega0 u' v := by
  simp only [pfx_omega0, Pi.add_apply]; ring
lemma pfx_om_add_right (u v v' : V 1) : omega0 u (v + v') = omega0 u v + omega0 u v' := by
  simp only [pfx_omega0, Pi.add_apply]; ring
lemma pfx_om_sub_left (u u' v : V 1) : omega0 (u - u') v = omega0 u v - omega0 u' v := by
  simp only [pfx_omega0, Pi.sub_apply]; ring
lemma pfx_om_sub_right (u v v' : V 1) : omega0 u (v - v') = omega0 u v - omega0 u v' := by
  simp only [pfx_omega0, Pi.sub_apply]; ring
lemma pfx_om_smul_left (a : ℝ) (u v : V 1) : omega0 (a • u) v = a * omega0 u v := by
  simp only [pfx_omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma pfx_om_smul_right (a : ℝ) (u v : V 1) : omega0 u (a • v) = a * omega0 u v := by
  simp only [pfx_omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma pfx_om_neg_left (u v : V 1) : omega0 (-u) v = -omega0 u v := by
  simp only [pfx_omega0, Pi.neg_apply]; ring
lemma pfx_om_neg_right (u v : V 1) : omega0 u (-v) = -omega0 u v := by
  simp only [pfx_omega0, Pi.neg_apply]; ring
lemma pfx_om_antisymm (u v : V 1) : omega0 u v = -omega0 v u := by
  simp only [pfx_omega0]; ring
lemma pfx_om_self (u : V 1) : omega0 u u = 0 := by
  simp only [pfx_omega0]; ring

/-- `ω₀(·, w)` as a continuous linear functional, linear in `w`. -/
noncomputable def pfxOmR : V 1 →L[ℝ] V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => LinearMap.toContinuousLinearMap
        { toFun := fun v => omega0 v w
          map_add' := fun u u' => pfx_om_add_left u u' w
          map_smul' := fun a u => pfx_om_smul_left a u w }
      map_add' := fun w w' => by ext v; simp [pfx_om_add_right]
      map_smul' := fun a w => by ext v; simp [pfx_om_smul_right] }

@[simp] lemma pfxOmR_apply (w v : V 1) : pfxOmR w v = omega0 v w := rfl

/-! ### `ξ` is closed under linear combinations -/

lemma pfx_liouville_add (x u v : V 1) : liouville x (u + v) = liouville x u + liouville x v := by
  simp only [liouville, pfx_om_add_right]; ring
lemma pfx_liouville_smul (x u : V 1) (a : ℝ) : liouville x (a • u) = a * liouville x u := by
  simp only [liouville, pfx_om_smul_right]; ring

lemma pfx_isInXi_add {H : V 1 → ℝ} {x u v : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v) :
    IsInXi H x (u + v) :=
  ⟨by rw [pfx_liouville_add, hu.1, hv.1, add_zero], by rw [map_add, hu.2, hv.2, add_zero]⟩

lemma pfx_isInXi_smul {H : V 1 → ℝ} {x u : V 1} (a : ℝ) (hu : IsInXi H x u) :
    IsInXi H x (a • u) :=
  ⟨by rw [pfx_liouville_smul, hu.1, mul_zero], by rw [map_smul, hu.2, smul_zero]⟩

lemma pfx_isInXi_neg {H : V 1 → ℝ} {x u : V 1} (hu : IsInXi H x u) : IsInXi H x (-u) := by
  simpa using pfx_isInXi_smul (-1) hu

lemma pfx_isInXi_sub {H : V 1 → ℝ} {x u v : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v) :
    IsInXi H x (u - v) := by
  simpa [sub_eq_add_neg] using pfx_isInXi_add hu (pfx_isInXi_neg hv)

/-! ### The two-dimensional identity on `ξ` -/

theorem pfx_two_dim (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) {u v w : V 1} (hu : IsInXi H x u) (hv : IsInXi H x v)
    (hw : IsInXi H x w) :
    omega0 u w • v = omega0 v w • u - omega0 v u • w :=
  omega0_smul_eq_sub_of_isInXi H hH hx hu hv hw

/-! ### A smooth section of `ξ` -/

/-- The quaternionic structure `j(v) = (-v₂, v₃, v₀, -v₁)`. -/
noncomputable def pfxJq : V 1 →L[ℝ] V 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![-v 2, v 3, v 0, -v 1]
      map_add' := fun u v => by
        ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a v => by
        ext k; fin_cases k <;> simp }

lemma pfxJq_apply (v : V 1) : pfxJq v = ![-v 2, v 3, v 0, -v 1] := rfl

lemma pfx_liouville_jq (x : V 1) : liouville x (pfxJq x) = 0 := by
  simp only [liouville, pfx_omega0, pfxJq_apply]
  simp
  ring

lemma pfx_liouville_self (x : V 1) : liouville x x = 0 := by
  simp only [liouville, pfx_om_self]; ring

/-- The section `e(x) = dH(x)(x) · j x - dH(x)(j x) · x` of `ξ`. -/
noncomputable def pfxE (H : V 1 → ℝ) (x : V 1) : V 1 :=
  fderiv ℝ H x x • pfxJq x - fderiv ℝ H x (pfxJq x) • x

lemma pfxE_isInXi (H : V 1 → ℝ) (x : V 1) : IsInXi H x (pfxE H x) := by
  refine ⟨?_, ?_⟩
  · simp only [pfxE, liouville, pfx_om_sub_right, pfx_om_smul_right]
    have h1 := pfx_liouville_jq x
    have h2 := pfx_liouville_self x
    simp only [liouville] at h1 h2
    have h1' : omega0 x (pfxJq x) = 0 := by linarith
    have h2' : omega0 x x = 0 := by linarith
    rw [h1', h2']; ring
  · simp only [pfxE, map_sub, map_smul, smul_eq_mul]; ring

lemma pfxE_ne_zero (H : V 1 → ℝ) (x : V 1) (hx : 0 < fderiv ℝ H x x) : pfxE H x ≠ 0 := by
  intro h
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    by_contra hle
    apply hx0
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    ext k; fin_cases k <;> simp [h0, h1, h2, h3]
  -- pair `e = 0` with `j x`
  have key : ∑ k : Fin 4, pfxE H x k * pfxJq x k =
      fderiv ℝ H x x * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    simp only [pfxE, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pfxJq_apply, Fin.sum_univ_four]
    simp
    ring
  rw [h] at key
  simp at key
  rcases key with h' | h'
  · linarith
  · linarith

lemma pfxE_contDiff (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (pfxE H) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)
  unfold pfxE
  refine ContDiff.sub ?_ ?_
  · exact (hd.clm_apply contDiff_id).smul pfxJq.contDiff
  · exact (hd.clm_apply pfxJq.contDiff).smul contDiff_id

end FiniteEnergyPlane

/-! The deformation `J₀ (a - b₁ K - b₂ J₀ K)`, `a = √(1 + b₁² + b₂²)`, of a linear map, and its
derivative in `(b₁, b₂)`. -/


namespace FiniteEnergyPlane

/-- `B = b₁ K + b₂ J₀ K`. -/
noncomputable def pfjB (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  b₁ • K + b₂ • (J₀ ∘L K)

lemma pfd_omega0 (u v : V 1) :
    omega0 u v = -u 1 * v 0 + u 0 * v 1 - u 3 * v 2 + u 2 * v 3 := by
  unfold omega0 dot j0
  simp [Fin.sum_univ_four]
  ring

noncomputable def pfjA (b₁ b₂ : ℝ) : ℝ := Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)

/-- The deformed structure `J₀ (a - B)`. -/
noncomputable def pfjJ (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  J₀ ∘L (pfjA b₁ b₂ • ContinuousLinearMap.id ℝ (V 1) - pfjB J₀ K b₁ b₂)

/-- Its derivative in the direction `(c₁, c₂)`. -/
noncomputable def pfjD (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) : V 1 →L[ℝ] V 1 :=
  J₀ ∘L (((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • ContinuousLinearMap.id ℝ (V 1) - pfjB J₀ K c₁ c₂)

lemma pfjA_pos (b₁ b₂ : ℝ) : 0 < pfjA b₁ b₂ := Real.sqrt_pos.2 (by positivity)

lemma pfjA_sq (b₁ b₂ : ℝ) : pfjA b₁ b₂ ^ 2 = 1 + b₁ ^ 2 + b₂ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma pfjB_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) (v : V 1) :
    pfjB J₀ K b₁ b₂ v = b₁ • K v + b₂ • J₀ (K v) := rfl

lemma pfjJ_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ : ℝ) (v : V 1) :
    pfjJ J₀ K b₁ b₂ v = J₀ (pfjA b₁ b₂ • v - pfjB J₀ K b₁ b₂ v) := rfl

lemma pfjD_apply (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    pfjD J₀ K b₁ b₂ c₁ c₂ v =
      J₀ (((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • v - pfjB J₀ K c₁ c₂ v) := rfl

lemma pfjJ_zero (J₀ K : V 1 →L[ℝ] V 1) : pfjJ J₀ K 0 0 = J₀ := by
  ext v
  simp [pfjJ_apply, pfjA, pfjB_apply]

lemma pfjB_add (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    pfjB J₀ K (b₁ + c₁) (b₂ + c₂) v = pfjB J₀ K b₁ b₂ v + pfjB J₀ K c₁ c₂ v := by
  simp only [pfjB_apply, add_smul]; abel

lemma pfjD_sub (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (v : V 1) :
    pfjD J₀ K b₁ b₂ c₁ c₂ v - pfjD J₀ K b₁ b₂ d₁ d₂ v = pfjD J₀ K b₁ b₂ (c₁ - d₁) (c₂ - d₂) v := by
  simp only [pfjD_apply, pfjB_apply, ← map_sub]
  congr 1
  rw [sub_smul, sub_smul]
  have : (b₁ * (c₁ - d₁) + b₂ * (c₂ - d₂)) / pfjA b₁ b₂ =
      (b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂ - (b₁ * d₁ + b₂ * d₂) / pfjA b₁ b₂ := by ring
  rw [this, sub_smul]; abel

lemma pfjD_norm_le (J₀ K : V 1 →L[ℝ] V 1) (b₁ b₂ c₁ c₂ : ℝ) (v : V 1) :
    ‖pfjD J₀ K b₁ b₂ c₁ c₂ v‖ ≤
      ‖J₀‖ * (1 + ‖K‖ + ‖J₀‖ * ‖K‖) * (|c₁| + |c₂|) * ‖v‖ := by
  have ha := pfjA_pos b₁ b₂
  have hsq := pfjA_sq b₁ b₂
  have hb₁ : |b₁| ≤ pfjA b₁ b₂ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b₂])
  have hb₂ : |b₂| ≤ pfjA b₁ b₂ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b₁])
  have hdot : |(b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂| ≤ |c₁| + |c₂| := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |b₁ * c₁ + b₂ * c₂| ≤ |b₁| * |c₁| + |b₂| * |c₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ pfjA b₁ b₂ * |c₁| + pfjA b₁ b₂ * |c₂| := by gcongr
      _ = (|c₁| + |c₂|) * pfjA b₁ b₂ := by ring
  rw [pfjD_apply, pfjB_apply]
  refine (J₀.le_opNorm _).trans ?_
  rw [mul_assoc ‖J₀‖, mul_assoc ‖J₀‖]
  gcongr
  have hK := K.le_opNorm v
  have hJK := J₀.le_opNorm (K v)
  calc ‖((b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂) • v - (c₁ • K v + c₂ • J₀ (K v))‖
      ≤ |(b₁ * c₁ + b₂ * c₂) / pfjA b₁ b₂| * ‖v‖ + (|c₁| * ‖K v‖ + |c₂| * ‖J₀ (K v)‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|c₁| + |c₂|) * ‖v‖ + (|c₁| * (‖K‖ * ‖v‖) + |c₂| * (‖J₀‖ * (‖K‖ * ‖v‖))) := by
        gcongr
        exact hJK.trans (by gcongr)
    _ ≤ (1 + ‖K‖ + ‖J₀‖ * ‖K‖) * (|c₁| + |c₂|) * ‖v‖ := by
        have := norm_nonneg v; have := norm_nonneg K; have := norm_nonneg J₀
        have := abs_nonneg c₁; have := abs_nonneg c₂
        nlinarith [mul_nonneg (mul_nonneg ‹0 ≤ ‖J₀‖› ‹0 ≤ ‖K‖›) (mul_nonneg ‹0 ≤ |c₁|› ‹0 ≤ ‖v‖›),
          mul_nonneg ‹0 ≤ ‖K‖› (mul_nonneg ‹0 ≤ |c₂|› ‹0 ≤ ‖v‖›)]
lemma pfm_contDiff_pfjJ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M N : X → V 1 →L[ℝ] V 1} {b₁ b₂ : X → ℝ} (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
    (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    ContDiff ℝ ∞ (fun z => pfjJ (M z) (N z) (b₁ z) (b₂ z)) := by
  unfold pfjJ pfjB pfjA
  have hs : ContDiff ℝ ∞ (fun z => Real.sqrt (1 + b₁ z ^ 2 + b₂ z ^ 2)) :=
    ((contDiff_const.add (hb₁.pow 2)).add (hb₂.pow 2)).sqrt fun z => by positivity
  exact hM.clm_comp ((hs.smul contDiff_const).sub ((hb₁.smul hN).add (hb₂.smul (hM.clm_comp hN))))

end FiniteEnergyPlane

/-! Pointwise algebra of the deformation `J = J₀ (a - b₁ K - b₂ J₀ K)`, `a = √(1 + b₁² + b₂²)`,
on one contact plane `ξ_x`. -/


namespace FiniteEnergyPlane

set_option linter.unusedSectionVars false

/-- The hypotheses at one point: `J₀` compatible on `ξ_x`, `K` an antilinear `ω₀`-skew involution. -/
structure PfjHyp (H : V 1 → ℝ) (x : V 1) (J₀ K : V 1 →L[ℝ] V 1) : Prop where
  Jm : ∀ v, IsInXi H x v → IsInXi H x (J₀ v)
  JJ : ∀ v, IsInXi H x v → J₀ (J₀ v) = -v
  Jpos : ∀ v, IsInXi H x v → v ≠ 0 → 0 < omega0 v (J₀ v)
  Jom : ∀ v w, IsInXi H x v → IsInXi H x w → omega0 (J₀ v) (J₀ w) = omega0 v w
  Km : ∀ v, IsInXi H x v → IsInXi H x (K v)
  KK : ∀ v, IsInXi H x v → K (K v) = v
  KJ : ∀ v, IsInXi H x v → K (J₀ v) = -(J₀ (K v))
  Kom : ∀ v w, IsInXi H x v → IsInXi H x w → omega0 (K v) w = -omega0 v (K w)

section
variable {H : V 1 → ℝ} {x : V 1} {J₀ K : V 1 →L[ℝ] V 1} (h : PfjHyp H x J₀ K)
include h

lemma PfjHyp.om_J_left {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 (J₀ v) w = -omega0 v (J₀ w) := by
  have := h.Jom (J₀ v) w (h.Jm v hv) hw
  rw [h.JJ v hv, pfx_om_neg_left] at this
  linarith

lemma PfjHyp.Bm (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) : IsInXi H x (pfjB J₀ K b₁ b₂ v) :=
  pfx_isInXi_add (pfx_isInXi_smul _ (h.Km v hv)) (pfx_isInXi_smul _ (h.Jm _ (h.Km v hv)))

lemma PfjHyp.BJ (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    pfjB J₀ K b₁ b₂ (J₀ v) = -(J₀ (pfjB J₀ K b₁ b₂ v)) := by
  simp only [pfjB_apply, h.KJ v hv, map_add, map_smul, map_neg, h.JJ _ (h.Km v hv)]
  simp only [smul_neg, neg_add]

lemma PfjHyp.BB (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    pfjB J₀ K b₁ b₂ (pfjB J₀ K b₁ b₂ v) = (b₁ ^ 2 + b₂ ^ 2) • v := by
  have hK := h.Km v hv
  simp only [pfjB_apply, map_add, map_smul, h.KK v hv, h.KJ _ hK, map_neg, h.JJ _ hv,
    h.JJ _ hK]
  module

lemma PfjHyp.Bom (b₁ b₂ : ℝ) {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 (pfjB J₀ K b₁ b₂ v) w = -omega0 v (pfjB J₀ K b₁ b₂ w) := by
  simp only [pfjB_apply, pfx_om_add_left, pfx_om_add_right, pfx_om_smul_left, pfx_om_smul_right]
  rw [h.Kom v w hv hw, h.om_J_left (h.Km v hv) hw, h.Kom v (J₀ w) hv (h.Jm w hw),
    h.KJ w hw, pfx_om_neg_right]
  ring

/-- `g(p, q) = ω₀(p, J₀ q)` is symmetric on `ξ_x`. -/
lemma PfjHyp.g_symm {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 v (J₀ w) = omega0 w (J₀ v) := by
  rw [pfx_om_antisymm w (J₀ v), h.om_J_left hv hw]; ring

lemma PfjHyp.g_nonneg {v : V 1} (hv : IsInXi H x v) : 0 ≤ omega0 v (J₀ v) := by
  by_cases h0 : v = 0
  · subst h0; simp [pfx_om_self]
  · exact (h.Jpos v hv h0).le

lemma PfjHyp.Jm' (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    IsInXi H x (pfjJ J₀ K b₁ b₂ v) :=
  h.Jm _ (pfx_isInXi_sub (pfx_isInXi_smul _ hv) (h.Bm b₁ b₂ hv))

lemma PfjHyp.JJ' (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    pfjJ J₀ K b₁ b₂ (pfjJ J₀ K b₁ b₂ v) = -v := by
  rw [pfjJ_apply, pfjJ_apply]
  set a := pfjA b₁ b₂
  set B := pfjB J₀ K b₁ b₂
  have hB := h.Bm b₁ b₂ hv
  have hu : IsInXi H x (a • v - B v) := pfx_isInXi_sub (pfx_isInXi_smul _ hv) hB
  have hBu : B (a • v - B v) = a • B v - (b₁ ^ 2 + b₂ ^ 2) • v := by
    rw [map_sub, map_smul, h.BB b₁ b₂ hv]
  have hsq : a ^ 2 = 1 + b₁ ^ 2 + b₂ ^ 2 := pfjA_sq b₁ b₂
  have hsum : a • (a • v - B v) + B (a • v - B v) = v := by
    rw [hBu]
    calc a • (a • v - B v) + (a • B v - (b₁ ^ 2 + b₂ ^ 2) • v)
        = (a ^ 2 - (b₁ ^ 2 + b₂ ^ 2)) • v := by module
      _ = v := by rw [hsq, show (1 + b₁ ^ 2 + b₂ ^ 2 - (b₁ ^ 2 + b₂ ^ 2)) = (1 : ℝ) by ring,
          one_smul]
  rw [h.BJ b₁ b₂ hu]
  have : a • J₀ (a • v - B v) - -J₀ (B (a • v - B v)) =
      J₀ (a • (a • v - B v) + B (a • v - B v)) := by
    rw [map_add, map_smul, sub_neg_eq_add]
  rw [this, hsum, h.JJ v hv]

lemma PfjHyp.Jom' (b₁ b₂ : ℝ) {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 (pfjJ J₀ K b₁ b₂ v) (pfjJ J₀ K b₁ b₂ w) = omega0 v w := by
  rw [pfjJ_apply, pfjJ_apply]
  set a := pfjA b₁ b₂
  set B := pfjB J₀ K b₁ b₂
  have hu : IsInXi H x (a • v - B v) := pfx_isInXi_sub (pfx_isInXi_smul _ hv) (h.Bm b₁ b₂ hv)
  have hu' : IsInXi H x (a • w - B w) := pfx_isInXi_sub (pfx_isInXi_smul _ hw) (h.Bm b₁ b₂ hw)
  rw [h.Jom _ _ hu hu']
  simp only [pfx_om_sub_left, pfx_om_sub_right, pfx_om_smul_left, pfx_om_smul_right]
  have h1 := h.Bom b₁ b₂ hv hw
  have h2 := h.Bom b₁ b₂ hv (h.Bm b₁ b₂ hw)
  rw [h.BB b₁ b₂ hw, pfx_om_smul_right] at h2
  have hsq : a ^ 2 = 1 + b₁ ^ 2 + b₂ ^ 2 := pfjA_sq b₁ b₂
  rw [h1, h2]
  linear_combination (omega0 v w) * hsq

lemma PfjHyp.Jpos' (b₁ b₂ : ℝ) {v : V 1} (hv : IsInXi H x v) (hv0 : v ≠ 0) :
    0 < omega0 v (pfjJ J₀ K b₁ b₂ v) := by
  rw [pfjJ_apply]
  set a := pfjA b₁ b₂
  set B := pfjB J₀ K b₁ b₂
  have hB := h.Bm b₁ b₂ hv
  have hu : IsInXi H x (a • v - B v) := pfx_isInXi_sub (pfx_isInXi_smul _ hv) hB
  have ha := pfjA_pos b₁ b₂
  have hsq : a ^ 2 = 1 + b₁ ^ 2 + b₂ ^ 2 := pfjA_sq b₁ b₂
  -- `2 a g(v, u) = g(u, u) + g(v, v)` with `u = a v - B v`
  have hgu := h.g_nonneg hu
  have hgv := h.Jpos v hv hv0
  have hsymm : omega0 (B v) (J₀ v) = omega0 v (J₀ (B v)) := h.g_symm hB hv
  have hBB : omega0 (B v) (J₀ (B v)) = (b₁ ^ 2 + b₂ ^ 2) * omega0 v (J₀ v) := by
    rw [h.Bom b₁ b₂ hv (h.Jm _ hB), h.BJ b₁ b₂ hB, h.BB b₁ b₂ hv, map_smul,
      pfx_om_neg_right, pfx_om_smul_right]
    ring
  have hexp : omega0 (a • v - B v) (J₀ (a • v - B v)) =
      a ^ 2 * omega0 v (J₀ v) - 2 * a * omega0 v (J₀ (B v)) + omega0 (B v) (J₀ (B v)) := by
    simp only [map_sub, map_smul, pfx_om_sub_left, pfx_om_sub_right, pfx_om_smul_left,
      pfx_om_smul_right]
    rw [hsymm]; ring
  have hlin : omega0 v (J₀ (a • v - B v)) = a * omega0 v (J₀ v) - omega0 v (J₀ (B v)) := by
    simp only [map_sub, map_smul, pfx_om_sub_right, pfx_om_smul_right]
  rw [hlin]
  rw [hexp, hBB] at hgu
  have : 2 * a * (a * omega0 v (J₀ v) - omega0 v (J₀ (B v))) =
      (a ^ 2 * omega0 v (J₀ v) - 2 * a * omega0 v (J₀ (B v)) +
        (b₁ ^ 2 + b₂ ^ 2) * omega0 v (J₀ v)) + omega0 v (J₀ v) := by
    linear_combination (omega0 v (J₀ v)) * hsq
  have hpos : 0 < 2 * a * (a * omega0 v (J₀ v) - omega0 v (J₀ (B v))) := by linarith
  exact pos_of_mul_pos_right hpos (by linarith)

end
/-- The hypotheses `PfjHyp` hold on `S` for the involution. -/
lemma pfm_hyp {H : V 1 → ℝ} {J₀ K : V 1 → V 1 →L[ℝ] V 1} (hJ₀ : IsCompatibleXiStructure H J₀)
    (hK : ∀ v w : V 1, ∀ x ∈ energySurface H, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
        omega0 (K x v) w = -omega0 v (K x w))
    {x : V 1} (hx : x ∈ energySurface H) : PfjHyp H x (J₀ x) (K x) where
  Jm v hv := (hJ₀.2 x hx v v hv hv).1
  JJ v hv := (hJ₀.2 x hx v v hv hv).2.1
  Jpos v hv := (hJ₀.2 x hx v v hv hv).2.2.1
  Jom v w hv hw := (hJ₀.2 x hx v w hv hw).2.2.2
  Km v hv := (hK v v x hx hv hv).1
  KK v hv := (hK v v x hx hv hv).2.1
  KJ v hv := (hK v v x hx hv hv).2.2.1
  Kom v w hv hw := (hK v w x hx hv hw).2.2.2

theorem pfj_compat_main (H : V 1 → ℝ) (J₀ K : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (hKs : ContDiff ℝ ∞ K)
    (hK : ∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
        omega0 (K x v) w = -omega0 v (K x w))
    (b₁ b₂ : V 1 → ℝ) (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    IsCompatibleXiStructure H (fun x => J₀ x ∘L
      (Real.sqrt (1 + b₁ x ^ 2 + b₂ x ^ 2) • ContinuousLinearMap.id ℝ (V 1) -
        (b₁ x • K x + b₂ x • (J₀ x ∘L K x)))) := by
  refine ⟨pfm_contDiff_pfjJ hJ₀.1 hKs hb₁ hb₂, fun x hx v w hv hw => ?_⟩
  have h := pfm_hyp hJ₀ (fun v w x hx hv hw => hK x hx v w hv hw) hx
  exact ⟨h.Jm' _ _ hv, h.JJ' _ _ hv, fun hv0 => h.Jpos' _ _ hv hv0, h.Jom' _ _ hv hw⟩

end FiniteEnergyPlane

/-! Pointwise tangent representation: every field tangent to the compatible structures at
`pfjJ J₀ K b₁ b₂` is a derivative `pfjD J₀ K b₁ b₂ τ₁ τ₂` on `ξ_x`. -/


namespace FiniteEnergyPlane

set_option linter.unusedSectionVars false

section
variable {H : V 1 → ℝ} {x : V 1} {J₀ K : V 1 →L[ℝ] V 1} (h : PfjHyp H x J₀ K)
include h

lemma PfjHyp.Bcross (b₁ b₂ c₁ c₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    pfjB J₀ K b₁ b₂ (pfjB J₀ K c₁ c₂ v) + pfjB J₀ K c₁ c₂ (pfjB J₀ K b₁ b₂ v) =
      (2 * (b₁ * c₁ + b₂ * c₂)) • v := by
  have h1 := h.BB (b₁ + c₁) (b₂ + c₂) hv
  have h2 := h.BB b₁ b₂ hv
  have h3 := h.BB c₁ c₂ hv
  have hbv := h.Bm b₁ b₂ hv
  have hcv := h.Bm c₁ c₂ hv
  rw [pfjB_add, pfjB_add, map_add, map_add] at h1
  rw [h2, h3] at h1
  have : (2 * (b₁ * c₁ + b₂ * c₂)) • v =
      ((b₁ + c₁) ^ 2 + (b₂ + c₂) ^ 2) • v - (b₁ ^ 2 + b₂ ^ 2) • v - (c₁ ^ 2 + c₂ ^ 2) • v := by
    rw [← sub_smul, ← sub_smul]; congr 1; ring
  rw [this, ← h1]; abel

/-- The derivative anticommutes with `J` on `ξ_x`. -/
lemma PfjHyp.DJ (b₁ b₂ c₁ c₂ : ℝ) {v : V 1} (hv : IsInXi H x v) :
    pfjD J₀ K b₁ b₂ c₁ c₂ (pfjJ J₀ K b₁ b₂ v) = -(pfjJ J₀ K b₁ b₂ (pfjD J₀ K b₁ b₂ c₁ c₂ v)) := by
  rw [pfjD_apply, pfjJ_apply, pfjJ_apply, pfjD_apply]
  set a := pfjA b₁ b₂
  set B := pfjB J₀ K b₁ b₂
  set C := pfjB J₀ K c₁ c₂
  set d := (b₁ * c₁ + b₂ * c₂) / a
  have hB := h.Bm b₁ b₂ hv
  have hC := h.Bm c₁ c₂ hv
  have hu : IsInXi H x (a • v - B v) := pfx_isInXi_sub (pfx_isInXi_smul _ hv) hB
  have hu' : IsInXi H x (d • v - C v) := pfx_isInXi_sub (pfx_isInXi_smul _ hv) hC
  rw [h.BJ c₁ c₂ hu, h.BJ b₁ b₂ hu']
  have hcross := h.Bcross b₁ b₂ c₁ c₂ hv
  have ha0 : a ≠ 0 := (pfjA_pos b₁ b₂).ne'
  have had : a * d = b₁ * c₁ + b₂ * c₂ := by
    simp only [d]; exact mul_div_cancel₀ _ ha0
  -- both sides are `J₀ (J₀ (...))`
  have e1 : d • J₀ (a • v - B v) - -J₀ (C (a • v - B v)) =
      J₀ (d • (a • v - B v) + C (a • v - B v)) := by rw [map_add, map_smul, sub_neg_eq_add]
  have e2 : a • J₀ (d • v - C v) - -J₀ (B (d • v - C v)) =
      J₀ (a • (d • v - C v) + B (d • v - C v)) := by rw [map_add, map_smul, sub_neg_eq_add]
  rw [e1, e2]
  have hs1 : IsInXi H x (d • (a • v - B v) + C (a • v - B v)) :=
    pfx_isInXi_add (pfx_isInXi_smul _ hu) (h.Bm c₁ c₂ hu)
  have hs2 : IsInXi H x (a • (d • v - C v) + B (d • v - C v)) :=
    pfx_isInXi_add (pfx_isInXi_smul _ hu') (h.Bm b₁ b₂ hu')
  rw [h.JJ _ hs1, h.JJ _ hs2, neg_neg]
  -- `-(d(av - Bv) + C(av - Bv)) = a(dv - Cv) + B(dv - Cv)`
  simp only [map_sub, map_smul]
  have : (2 * (a * d)) • v = B (C v) + C (B v) := by rw [had]; exact hcross.symm
  rw [neg_eq_iff_add_eq_zero]
  calc d • (a • v - B v) + (a • C v - C (B v)) + (a • (d • v - C v) + (d • B v - B (C v)))
      = (2 * (a * d)) • v - (B (C v) + C (B v)) := by module
    _ = 0 := by rw [this, sub_self]

/-- An antilinear map of `ξ_x` is a combination of `K` and `J₀ K`. -/
lemma PfjHyp.antilinear_eq (hH : IsStrictlyStarShapedLevel H) (hx : x ∈ energySurface H)
    (T : V 1 →L[ℝ] V 1) (hTm : ∀ v, IsInXi H x v → IsInXi H x (T v))
    (hTJ : ∀ v, IsInXi H x v → T (J₀ v) = -(J₀ (T v)))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) {v : V 1} (hv : IsInXi H x v) :
    pfjB J₀ K (omega0 (T e) (J₀ e) / omega0 e (J₀ e)) (-omega0 (T e) e / omega0 e (J₀ e)) v =
      T v := by
  have hn : 0 < omega0 e (J₀ e) := h.Jpos e he he0
  set n := omega0 e (J₀ e)
  set τ₁ := omega0 (T e) (J₀ e) / n
  set τ₂ := -omega0 (T e) e / n
  set Bt := pfjB J₀ K τ₁ τ₂
  have hJe : IsInXi H x (J₀ e) := h.Jm e he
  have hTe := hTm e he
  -- `Bt e = T e`
  have hBe : Bt e = T e := by
    have h2 := pfx_two_dim H hH hx he hTe hJe
    simp only [Bt, pfjB_apply, hKe]
    apply smul_right_injective (V 1) hn.ne'
    simp only [smul_add, smul_smul]
    rw [h2]
    simp only [τ₁, τ₂, n]
    rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne', neg_smul, sub_eq_add_neg]
  -- antilinearity of `Bt`
  have hBJ : ∀ w, IsInXi H x w → Bt (J₀ w) = -(J₀ (Bt w)) := fun w hw => h.BJ τ₁ τ₂ hw
  have hdec : n • v = omega0 v (J₀ e) • e - omega0 v e • J₀ e := pfx_two_dim H hH hx he hv hJe
  apply smul_right_injective (V 1) hn.ne'
  simp only
  rw [← map_smul, ← map_smul, hdec, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
    hBJ e he, hTJ e he, hBe]

/-- Every field tangent at `J = pfjJ J₀ K b₁ b₂` equals a derivative `pfjD` on `ξ_x`. -/
lemma PfjHyp.tangent_eq (hH : IsStrictlyStarShapedLevel H) (hx : x ∈ energySurface H)
    (b₁ b₂ : ℝ) (A : V 1 →L[ℝ] V 1) (hAm : ∀ v, IsInXi H x v → IsInXi H x (A v))
    (hAJ : ∀ v, IsInXi H x v → A (pfjJ J₀ K b₁ b₂ v) = -(pfjJ J₀ K b₁ b₂ (A v)))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) {v : V 1} (hv : IsInXi H x v) :
    let T : V 1 →L[ℝ] V 1 := (1 / 2 : ℝ) • (J₀ ∘L A - A ∘L J₀)
    pfjD J₀ K b₁ b₂ (omega0 (T e) (J₀ e) / omega0 e (J₀ e))
      (-omega0 (T e) e / omega0 e (J₀ e)) v = A v := by
  intro T
  have hTm : ∀ w, IsInXi H x w → IsInXi H x (T w) := fun w hw => by
    simp only [T, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    exact pfx_isInXi_smul _ (pfx_isInXi_sub (h.Jm _ (hAm w hw)) (hAm _ (h.Jm w hw)))
  have hTJ : ∀ w, IsInXi H x w → T (J₀ w) = -(J₀ (T w)) := fun w hw => by
    simp only [T, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, h.JJ w hw, h.JJ _ (hAm w hw), map_neg]
    module
  set τ₁ := omega0 (T e) (J₀ e) / omega0 e (J₀ e)
  set τ₂ := -omega0 (T e) e / omega0 e (J₀ e)
  have hBT : ∀ w, IsInXi H x w → pfjB J₀ K τ₁ τ₂ w = T w :=
    fun w hw => h.antilinear_eq hH hx T hTm hTJ he he0 hKe hw
  -- `D = A - J̇`
  set D : V 1 →L[ℝ] V 1 := A - pfjD J₀ K b₁ b₂ τ₁ τ₂
  have hDapp : ∀ w, D w = A w - pfjD J₀ K b₁ b₂ τ₁ τ₂ w := fun w => rfl
  have hDdm : ∀ w, IsInXi H x w → IsInXi H x (pfjD J₀ K b₁ b₂ τ₁ τ₂ w) := fun w hw => by
    rw [pfjD_apply]
    exact h.Jm _ (pfx_isInXi_sub (pfx_isInXi_smul _ hw) (h.Bm τ₁ τ₂ hw))
  have hDm : ∀ w, IsInXi H x w → IsInXi H x (D w) := fun w hw => by
    rw [hDapp]; exact pfx_isInXi_sub (hAm w hw) (hDdm w hw)
  -- `D` commutes with `J₀`
  have hDJ0 : ∀ w, IsInXi H x w → D (J₀ w) = J₀ (D w) := fun w hw => by
    have hJw := h.Jm w hw
    have hT2 : (2 : ℝ) • T w = J₀ (A w) - A (J₀ w) := by
      simp only [T, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply, smul_smul]; norm_num
    rw [hDapp, hDapp, pfjD_apply, pfjD_apply, h.BJ τ₁ τ₂ hw, hBT w hw]
    have hBw : IsInXi H x (pfjB J₀ K τ₁ τ₂ w) := h.Bm τ₁ τ₂ hw
    rw [hBT w hw] at hBw
    simp only [map_sub, map_smul, map_neg, h.JJ w hw, h.JJ _ hBw]
    rw [show A (J₀ w) = J₀ (A w) - (2 : ℝ) • T w by rw [hT2]; abel]
    module
  -- `D` anticommutes with `J`
  have hDJ : ∀ w, IsInXi H x w → D (pfjJ J₀ K b₁ b₂ w) = -(pfjJ J₀ K b₁ b₂ (D w)) := fun w hw => by
    rw [hDapp, hAJ w hw, h.DJ b₁ b₂ τ₁ τ₂ hw, hDapp w, map_sub]; abel
  -- conclude `D v = 0`
  have hY : ∀ w, IsInXi H x w →
      (2 * pfjA b₁ b₂) • D w = D (pfjB J₀ K b₁ b₂ w) + pfjB J₀ K b₁ b₂ (D w) := fun w hw => by
    have hBw := h.Bm b₁ b₂ hw
    have hDw := hDm w hw
    have hu : IsInXi H x (pfjA b₁ b₂ • w - pfjB J₀ K b₁ b₂ w) :=
      pfx_isInXi_sub (pfx_isInXi_smul _ hw) hBw
    have h1 : J₀ (pfjA b₁ b₂ • D w - D (pfjB J₀ K b₁ b₂ w)) =
        -J₀ (pfjA b₁ b₂ • D w - pfjB J₀ K b₁ b₂ (D w)) := by
      have := hDJ w hw
      rw [pfjJ_apply, pfjJ_apply, hDJ0 _ hu, map_sub (D), map_smul (D)] at this
      exact this
    have hz : J₀ ((2 * pfjA b₁ b₂) • D w -
        (D (pfjB J₀ K b₁ b₂ w) + pfjB J₀ K b₁ b₂ (D w))) = 0 := by
      simp only [map_sub, map_add, map_smul] at h1 ⊢
      linear_combination (norm := module) h1
    have hmem : IsInXi H x ((2 * pfjA b₁ b₂) • D w -
        (D (pfjB J₀ K b₁ b₂ w) + pfjB J₀ K b₁ b₂ (D w))) :=
      pfx_isInXi_sub (pfx_isInXi_smul _ hDw) (pfx_isInXi_add (hDm _ hBw) (h.Bm b₁ b₂ hDw))
    have := h.JJ _ hmem
    rw [hz, map_zero] at this
    exact sub_eq_zero.1 (neg_eq_zero.1 this.symm)
  set a := pfjA b₁ b₂
  set B := pfjB J₀ K b₁ b₂
  have hYv := hY v hv
  have hYJ := hY (J₀ v) (h.Jm v hv)
  have hDv := hDm v hv
  rw [hDJ0 v hv, h.BJ b₁ b₂ hv, map_neg, hDJ0 _ (h.Bm b₁ b₂ hv), h.BJ b₁ b₂ hDv] at hYJ
  -- `J₀ (2a Dv) = -(J₀ (D Bv) + J₀ (B Dv))` and `2a Dv = D Bv + B Dv`
  have hJ0 : J₀ ((2 * a) • D v) = 0 := by
    have e1 : J₀ ((2 * a) • D v) = (2 * a) • J₀ (D v) := map_smul _ _ _
    have e2 : J₀ ((2 * a) • D v) = J₀ (D (B v)) + J₀ (B (D v)) := by rw [hYv, map_add]
    have e3 : (2 * a) • J₀ (D v) = -J₀ (D (B v)) + -J₀ (B (D v)) := hYJ
    have : (2 : ℝ) • J₀ ((2 * a) • D v) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [e2]; rw [e1, e3]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hmem : IsInXi H x ((2 * a) • D v) := pfx_isInXi_smul _ hDv
  have h2a := h.JJ _ hmem
  rw [hJ0, map_zero] at h2a
  have h0 : (2 * a) • D v = 0 := neg_eq_zero.1 h2a.symm
  have ha : (2 * a) ≠ 0 := by have := pfjA_pos b₁ b₂; positivity
  have hD0 : D v = 0 := (smul_eq_zero.1 h0).resolve_left ha
  rw [hDapp, sub_eq_zero] at hD0
  exact hD0.symm

end

theorem pfr_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (J₀ K : V 1 →L[ℝ] V 1)
    (hJ₀ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J₀ v) ∧ J₀ (J₀ v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J₀ v)) ∧
        omega0 (J₀ v) (J₀ w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J₀ v) = -(J₀ (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) (b₁ b₂ : ℝ) (A : V 1 →L[ℝ] V 1)
    (hA : ∀ v : V 1, IsInXi H x v → IsInXi H x (A v) ∧
      A (J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • v - (b₁ • K v + b₂ • J₀ (K v)))) =
        -(J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • A v - (b₁ • K (A v) + b₂ • J₀ (K (A v))))))
    {v : V 1} (hv : IsInXi H x v) :
    let c₁ := omega0 (J₀ (A e) - A (J₀ e)) (J₀ e) / (2 * omega0 e (J₀ e))
    let c₂ := -omega0 (J₀ (A e) - A (J₀ e)) e / (2 * omega0 e (J₀ e))
    J₀ (((b₁ * c₁ + b₂ * c₂) / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)) • v -
      (c₁ • K v + c₂ • J₀ (K v))) = A v := by
  intro c₁ c₂
  have h : PfjHyp H x J₀ K :=
    { Jm := fun v hv => (hJ₀ v v hv hv).1
      JJ := fun v hv => (hJ₀ v v hv hv).2.1
      Jpos := fun v hv => (hJ₀ v v hv hv).2.2.1
      Jom := fun v w hv hw => (hJ₀ v w hv hw).2.2.2
      Km := fun v hv => (hK v v hv hv).1
      KK := fun v hv => (hK v v hv hv).2.1
      KJ := fun v hv => (hK v v hv hv).2.2.1
      Kom := fun v w hv hw => (hK v w hv hw).2.2.2 }
  have hrep := h.tangent_eq hH hx b₁ b₂ A (fun w hw => (hA w hw).1) (fun w hw => (hA w hw).2)
    he he0 hKe hv
  simp only at hrep
  have hTe : ((1 / 2 : ℝ) • (J₀ ∘L A - A ∘L J₀)) e = (1 / 2 : ℝ) • (J₀ (A e) - A (J₀ e)) := rfl
  have hn : omega0 e (J₀ e) ≠ 0 := (h.Jpos e he he0).ne'
  have e1 : omega0 (((1 / 2 : ℝ) • (J₀ ∘L A - A ∘L J₀)) e) (J₀ e) / omega0 e (J₀ e) = c₁ := by
    rw [hTe, pfx_om_smul_left]; simp only [c₁]; field_simp
  have e2 : -omega0 (((1 / 2 : ℝ) • (J₀ ∘L A - A ∘L J₀)) e) e / omega0 e (J₀ e) = c₂ := by
    rw [hTe, pfx_om_smul_left]; simp only [c₂]; field_simp
  rw [e1, e2] at hrep
  exact hrep

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (J₀ K : V 1 →L[ℝ] V 1)
    (hJ₀ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J₀ v) ∧ J₀ (J₀ v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J₀ v)) ∧
        omega0 (J₀ v) (J₀ w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J₀ v) = -(J₀ (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) (b₁ b₂ : ℝ) (A : V 1 →L[ℝ] V 1)
    (hA : ∀ v : V 1, IsInXi H x v → IsInXi H x (A v) ∧
      A (J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • v - (b₁ • K v + b₂ • J₀ (K v)))) =
        -(J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • A v - (b₁ • K (A v) + b₂ • J₀ (K (A v))))))
    {v : V 1} (hv : IsInXi H x v) :
    let c₁ := omega0 (J₀ (A e) - A (J₀ e)) (J₀ e) / (2 * omega0 e (J₀ e))
    let c₂ := -omega0 (J₀ (A e) - A (J₀ e)) e / (2 * omega0 e (J₀ e))
    J₀ (((b₁ * c₁ + b₂ * c₂) / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)) • v -
      (c₁ • K v + c₂ • J₀ (K v))) = A v :=
  pfr_main H hH hx J₀ K hJ₀ hK he he0 hKe b₁ b₂ A hA hv
