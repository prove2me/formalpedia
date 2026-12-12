-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_xiConjugation
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T11:50:33.949833+00:00
-- url     : https://prove2.me/submissions/04af74c7-3766-419b-97c2-1afd6a846488

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_c9.hex_e1.Thm_FiniteEnergyPlane_omega0_smul_eq_sub_of_isInXi
import Mathlib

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

/-! A smooth antilinear involution of `ξ` for a compatible `J₀`. -/


namespace FiniteEnergyPlane

set_option linter.unusedSectionVars false

section
variable (H : V 1 → ℝ) (J₀ : V 1 → V 1 →L[ℝ] V 1)

noncomputable def pfkN (x : V 1) : ℝ := omega0 (pfxE H x) (J₀ x (pfxE H x))

noncomputable def pfkR (x : V 1) : ℝ := pfkN H J₀ x / (pfkN H J₀ x ^ 2 + (H x - 1) ^ 2)

noncomputable def pfkK (x : V 1) : V 1 →L[ℝ] V 1 :=
  pfkR H J₀ x • ((pfxOmR (J₀ x (pfxE H x))).smulRight (pfxE H x) +
    (pfxOmR (pfxE H x)).smulRight (J₀ x (pfxE H x)))

lemma pfkK_apply (x v : V 1) : pfkK H J₀ x v = pfkR H J₀ x •
    (omega0 v (J₀ x (pfxE H x)) • pfxE H x + omega0 v (pfxE H x) • J₀ x (pfxE H x)) := by
  simp [pfkK]

end

variable {H : V 1 → ℝ} {J₀ : V 1 → V 1 →L[ℝ] V 1}

/-- Consequences of compatibility at a point. -/
lemma pfk_J_mem (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1} (hx : x ∈ energySurface H) {v : V 1}
    (hv : IsInXi H x v) : IsInXi H x (J₀ x v) := (hJ₀.2 x hx v v hv hv).1

lemma pfk_JJ (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1} (hx : x ∈ energySurface H) {v : V 1}
    (hv : IsInXi H x v) : J₀ x (J₀ x v) = -v := (hJ₀.2 x hx v v hv hv).2.1

lemma pfk_om_JJ (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1} (hx : x ∈ energySurface H)
    {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 (J₀ x v) (J₀ x w) = omega0 v w := (hJ₀.2 x hx v w hv hw).2.2.2

lemma pfk_om_J_left (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1} (hx : x ∈ energySurface H)
    {v w : V 1} (hv : IsInXi H x v) (hw : IsInXi H x w) :
    omega0 (J₀ x v) w = -omega0 v (J₀ x w) := by
  have := pfk_om_JJ hJ₀ hx (pfk_J_mem hJ₀ hx hv) hw
  rw [pfk_JJ hJ₀ hx hv, pfx_om_neg_left] at this
  linarith

lemma pfkN_pos (hH : IsStrictlyStarShapedLevel H) (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1}
    (hx : x ∈ energySurface H) : 0 < pfkN H J₀ x := by
  have hE := pfxE_isInXi H x
  exact (hJ₀.2 x hx _ _ hE hE).2.2.1 (pfxE_ne_zero H x (hH.2.2 x hx))

lemma pfkR_mul_N (hH : IsStrictlyStarShapedLevel H) (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1}
    (hx : x ∈ energySurface H) : pfkR H J₀ x * pfkN H J₀ x = 1 := by
  have hn := pfkN_pos hH hJ₀ hx
  have h1 : H x = 1 := hx
  simp only [pfkR, h1, sub_self]
  rw [show (0:ℝ) ^ 2 = 0 by norm_num, add_zero]
  field_simp

lemma pfk_den_ne (hH : IsStrictlyStarShapedLevel H) (hJ₀ : IsCompatibleXiStructure H J₀)
    (x : V 1) : pfkN H J₀ x ^ 2 + (H x - 1) ^ 2 ≠ 0 := by
  by_cases h : H x = 1
  · have := pfkN_pos hH hJ₀ (x := x) h; positivity
  · have : (H x - 1) ^ 2 > 0 := by
      have : H x - 1 ≠ 0 := sub_ne_zero.2 h
      positivity
    positivity

lemma pfkK_contDiff (hH : IsStrictlyStarShapedLevel H) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ContDiff ℝ ∞ (pfkK H J₀) := by
  have hE := pfxE_contDiff H hH.1
  have hJE : ContDiff ℝ ∞ fun x => J₀ x (pfxE H x) := hJ₀.1.clm_apply hE
  have hN : ContDiff ℝ ∞ (pfkN H J₀) := by
    have : pfkN H J₀ = fun x => pfxOmR (J₀ x (pfxE H x)) (pfxE H x) := rfl
    rw [this]
    exact (pfxOmR.contDiff.comp hJE).clm_apply hE
  have hR : ContDiff ℝ ∞ (pfkR H J₀) :=
    hN.div ((hN.pow 2).add ((hH.1.sub contDiff_const).pow 2)) (pfk_den_ne hH hJ₀)
  unfold pfkK
  refine hR.smul (ContDiff.add ?_ ?_)
  · exact (pfxOmR.contDiff.comp hJE).smulRight hE
  · exact (pfxOmR.contDiff.comp hE).smulRight hJE

section pointwise
variable (hH : IsStrictlyStarShapedLevel H) (hJ₀ : IsCompatibleXiStructure H J₀) {x : V 1}
  (hx : x ∈ energySurface H)
include hH hJ₀ hx

lemma pfkK_mem {v : V 1} (_hv : IsInXi H x v) : IsInXi H x (pfkK H J₀ x v) := by
  rw [pfkK_apply]
  have hE := pfxE_isInXi H x
  exact pfx_isInXi_smul _ (pfx_isInXi_add (pfx_isInXi_smul _ hE)
    (pfx_isInXi_smul _ (pfk_J_mem hJ₀ hx hE)))

lemma pfkK_e : pfkK H J₀ x (pfxE H x) = pfxE H x := by
  rw [pfkK_apply, pfx_om_self, zero_smul, add_zero, smul_smul]
  change (pfkR H J₀ x * pfkN H J₀ x) • pfxE H x = _
  rw [pfkR_mul_N hH hJ₀ hx, one_smul]

lemma pfkK_K {v : V 1} (hv : IsInXi H x v) : pfkK H J₀ x (pfkK H J₀ x v) = v := by
  set E := pfxE H x
  set F := J₀ x E
  set r := pfkR H J₀ x
  have hE : IsInXi H x E := pfxE_isInXi H x
  have hF : IsInXi H x F := pfk_J_mem hJ₀ hx hE
  have hrn : r * omega0 E F = 1 := pfkR_mul_N hH hJ₀ hx
  have h2 := pfx_two_dim H hH hx hE hv hF
  rw [pfkK_apply, pfkK_apply]
  simp only [pfx_om_smul_left, pfx_om_add_left, pfx_om_self]
  have hFE : omega0 F E = -omega0 E F := pfx_om_antisymm F E
  rw [hFE]
  -- target: r • ((r * (α * ω(E,F) + β * 0)) • E + (r * (α * 0 + β * -ω(E,F))) • F) = v
  have : v = r • (omega0 v F • E - omega0 v E • F) := by
    rw [← h2, smul_smul, hrn, one_smul]
  conv_rhs => rw [this]
  congr 1
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  · congr 1; linear_combination (omega0 v F) * hrn
  · congr 1; linear_combination (-omega0 v E) * hrn

lemma pfkK_J {v : V 1} (hv : IsInXi H x v) :
    pfkK H J₀ x (J₀ x v) = -(J₀ x (pfkK H J₀ x v)) := by
  set E := pfxE H x
  set F := J₀ x E
  have hE : IsInXi H x E := pfxE_isInXi H x
  have h1 : omega0 (J₀ x v) F = omega0 v E := pfk_om_JJ hJ₀ hx hv hE
  have h2 : omega0 (J₀ x v) E = -omega0 v F := pfk_om_J_left hJ₀ hx hv hE
  have hJF : J₀ x F = -E := pfk_JJ hJ₀ hx hE
  rw [pfkK_apply, pfkK_apply, h1, h2, map_smul, map_add, map_smul, map_smul, hJF]
  rw [← smul_neg]
  congr 1
  rw [smul_neg, neg_smul, neg_add, neg_neg, add_comm]

lemma pfkK_om (v w : V 1) : omega0 (pfkK H J₀ x v) w = -omega0 v (pfkK H J₀ x w) := by
  rw [pfkK_apply, pfkK_apply]
  simp only [pfx_om_smul_left, pfx_om_smul_right, pfx_om_add_left, pfx_om_add_right]
  rw [pfx_om_antisymm (pfxE H x) w, pfx_om_antisymm (J₀ x (pfxE H x)) w]
  ring

end pointwise

/-- A smooth antilinear involution of `ξ` with a smooth fixed section. -/
theorem pfk_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (K : V 1 → V 1 →L[ℝ] V 1) (e : V 1 → V 1), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ e ∧
      ∀ x ∈ energySurface H, IsInXi H x (e x) ∧ e x ≠ 0 ∧ K x (e x) = e x ∧
        ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
            omega0 (K x v) w = -omega0 v (K x w) :=
  ⟨pfkK H J₀, pfxE H, pfkK_contDiff hH hJ₀, pfxE_contDiff H hH.1, fun x hx =>
    ⟨pfxE_isInXi H x, pfxE_ne_zero H x (hH.2.2 x hx), pfkK_e hH hJ₀ hx, fun v w hv _ =>
      ⟨pfkK_mem hH hJ₀ hx hv, pfkK_K hH hJ₀ hx hv, pfkK_J hH hJ₀ hx hv, pfkK_om hH hJ₀ hx v w⟩⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (K : V 1 → V 1 →L[ℝ] V 1) (e : V 1 → V 1), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ e ∧
      ∀ x ∈ energySurface H, IsInXi H x (e x) ∧ e x ≠ 0 ∧ K x (e x) = e x ∧
        ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
            omega0 (K x v) w = -omega0 v (K x w) :=
  pfk_main H hH J₀ hJ₀
