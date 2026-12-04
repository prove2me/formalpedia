-- Prove2me | solution 1 for FiniteEnergyPlane.ds_aCoord_eq_liouville_dt_proj
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T17:50:47.352485+00:00
-- url     : https://prove2.me/submissions/e01c1e28-ee79-4b8e-bf58-7fe656e1dbab

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj

open Set Metric Filter Topology
open FiniteEnergyPlane
open scoped ContDiff

set_option linter.all false
set_option autoImplicit false


namespace BPHL

variable {n : ℕ}


/-- partner index -/
def pt (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

lemma j0_add (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [j0, Pi.add_apply]; split_ifs <;> ring

lemma j0_smul (c : ℝ) (u : V n) : j0 (c • u) = c • j0 u := by
  funext k; simp only [j0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

noncomputable def j0L : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := j0_add, map_smul' := j0_smul }

@[simp] lemma j0L_apply (u : V n) : j0L u = j0 u := rfl

lemma dot_j0_anti (u v : V n) : dot (j0 u) v = - dot (j0 v) u := by
  rw [eq_neg_iff_add_eq_zero, dot, dot, ← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun k _ => pt k) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro k _
    simp only [pt, j0]
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) + 1 - 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp
      rw [this]; ring
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [hk, h1, ↓reduceIte, ↓reduceDIte]
      have : (⟨(k:ℕ) - 1 + 1, by have := k.2; omega⟩ : Fin (2 * (n + 1))) = k := by
        ext; simp; omega
      rw [this]; ring
  · intro k _ _ h
    simp only [pt] at h; split_ifs at h with hk <;> simp only [Fin.ext_iff] at h <;> omega
  · intro k _
    by_cases hk : (k : ℕ) % 2 = 0
    · have h1 : ((k : ℕ) + 1) % 2 ≠ 0 := by omega
      simp only [pt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega
    · have h1 : ((k : ℕ) - 1) % 2 = 0 := by omega
      simp only [pt, hk, h1, ↓reduceDIte, Fin.ext_iff]; omega

lemma omega0_anti (u v : V n) : omega0 u v = - omega0 v u := dot_j0_anti u v

lemma omega0_self (u : V n) : omega0 u u = 0 := by
  have := omega0_anti u u; linarith

lemma omega0_add_left (u u' v : V n) : omega0 (u + u') v = omega0 u v + omega0 u' v := by
  simp [omega0, dot, j0_add, add_mul, Finset.sum_add_distrib]

lemma omega0_smul_left (c : ℝ) (u v : V n) : omega0 (c • u) v = c * omega0 u v := by
  simp [omega0, dot, j0_smul, Finset.mul_sum, mul_assoc]

lemma omega0_add_right (u v v' : V n) : omega0 u (v + v') = omega0 u v + omega0 u v' := by
  simp [omega0, dot, mul_add, Finset.sum_add_distrib]

lemma omega0_smul_right (c : ℝ) (u v : V n) : omega0 u (c • v) = c * omega0 u v := by
  simp [omega0, dot, Finset.mul_sum]; congr 1; funext k; ring

lemma omega0_sub_right (u v v' : V n) : omega0 u (v - v') = omega0 u v - omega0 u v' := by
  rw [sub_eq_add_neg, omega0_add_right, show -v' = (-1:ℝ) • v' by simp, omega0_smul_right]; ring

lemma liouvilleCLM_apply (x v : V n) : liouvilleCLM x v = liouville x v := by
  simp [liouvilleCLM, liouville, omega0, dot]
  ring

lemma scaleToS_pos (H : V n → ℝ) (y : V n) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

lemma proj_eq (H : V n → ℝ) (y : V n) : proj H y = scaleToS H y • y := rfl

lemma exp_aCoord (H : V n → ℝ) (y : V n) : Real.exp (2 * aCoord H y) = (scaleToS H y)⁻¹ := by
  rw [aCoord, show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log (scaleToS_pos H y)]


/-- Algebra of `J̃` at `y ≠ 0` with `x = proj y ∈ S`. -/
lemma jtilde_AL (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (y : V n)
    (hx : H (proj H y) = 1) (v : V n) :
    fderiv ℝ H (proj H y) (Jtilde H J y v) =
        -(scaleToS H y * liouvilleCLM (proj H y) v) * (2 * fderiv ℝ H (proj H y) y) ∧
      liouvilleCLM (proj H y) (Jtilde H J y v) =
        (scaleToS H y / (2 * fderiv ℝ H (proj H y) (proj H y)) * fderiv ℝ H (proj H y) v) *
          (scaleToS H y)⁻¹ := by
  set x := proj H y with hxdef
  set r := scaleToS H y with hrdef
  have hr : 0 < r := scaleToS_pos H y
  have hxS : x ∈ energySurface H := hx
  obtain ⟨-, hLR, hAR, -⟩ := reeb_spec H hH x hxS
  have hAx : 0 < fderiv ℝ H x x := hH.2.2 x hx
  have hyx : y = r⁻¹ • x := by rw [hxdef, proj_eq, ← hrdef, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hLy : liouvilleCLM x y = 0 := by
    rw [liouvilleCLM_apply, liouville, hyx, omega0_smul_right, omega0_self]; simp
  have hAy : fderiv ℝ H x y = r⁻¹ * fderiv ℝ H x x := by rw [hyx, map_smul, smul_eq_mul]
  set α : ℝ := r / (2 * (fderiv ℝ H x) x) * (fderiv ℝ H x) v
  set β : ℝ := r * (liouvilleCLM x) v
  set ζ : V n := v - α • ((2:ℝ) • y) - β • (r⁻¹ • reeb H x)
  have hLR' : (liouvilleCLM x) (reeb H x) = 1 := by rw [liouvilleCLM_apply]; exact hLR
  have hζ : IsInXi H x ζ := by
    constructor
    · rw [← liouvilleCLM_apply]
      simp only [ζ, map_sub, map_smul, smul_eq_mul, hLy, hLR']
      field_simp; ring
    · simp only [ζ, map_sub, map_smul, smul_eq_mul, hAR, hAy, α]
      field_simp; ring
  have hJζ := (hJ.2 x hxS ζ ζ hζ hζ).1
  have hJt : Jtilde H J y v = α • (r⁻¹ • reeb H x) - β • ((2:ℝ) • y) + J x ζ := by
    simp only [Jtilde, ← hxdef, ← hrdef, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl
  have hLJ : (liouvilleCLM x) (J x ζ) = 0 := by rw [liouvilleCLM_apply]; exact hJζ.1
  constructor
  · rw [hJt]; simp only [map_add, map_sub, map_smul, smul_eq_mul, hAR, hJζ.2, β, hAy]; ring
  · rw [hJt]; simp only [map_add, map_sub, map_smul, smul_eq_mul, hLR', hLy, hLJ, α]; ring


lemma fderiv_u_at (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0) (v : ℂ) :
    fderiv ℝ u z v = (Real.exp (2 * aCoord H (u z)) * (2 * fderiv ℝ (fun z => aCoord H (u z)) z v)) •
        proj H (u z) + Real.exp (2 * aCoord H (u z)) • fderiv ℝ (fun z => proj H (u z)) z v := by
  obtain ⟨-, -, -, hrel, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  obtain ⟨hAc, hPc⟩ := contDiffAt_aCoord_proj H hH (u z) hz
  have hAd : DifferentiableAt ℝ (fun z => aCoord H (u z)) z := (hAc.differentiableAt (by simp)).comp z hdu
  have hWd : DifferentiableAt ℝ (fun z => proj H (u z)) z := (hPc.differentiableAt (by simp)).comp z hdu
  have hA := hAd.hasFDerivAt
  have hW := hWd.hasFDerivAt
  have hE := (hA.const_mul 2).exp
  have hD := hE.smul hW
  have hev : ∀ᶠ w in 𝓝 z, u w ≠ 0 := hdu.continuousAt.eventually_ne hz
  have hD' : HasFDerivAt u _ z :=
    hD.congr_of_eventuallyEq (hev.mono fun w hw => (hrel _ hw).2)
  rw [hD'.fderiv]
  simp only [Function.comp_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  abel

lemma dH_w_at (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0) (v : ℂ) :
    fderiv ℝ H (proj H (u z)) (fderiv ℝ (fun z => proj H (u z)) z v) = 0 := by
  obtain ⟨-, -, -, hrel, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  obtain ⟨-, hPc⟩ := contDiffAt_aCoord_proj H hH (u z) hz
  have hWd : DifferentiableAt ℝ (fun z => proj H (u z)) z := (hPc.differentiableAt (by simp)).comp z hdu
  have hW := hWd.hasFDerivAt
  have hc := (hH.1.differentiable (by simp) (proj H (u z))).hasFDerivAt.comp z hW
  have hev : ∀ᶠ w in 𝓝 z, u w ≠ 0 := hdu.continuousAt.eventually_ne hz
  have h2 : HasFDerivAt (fun z => H (proj H (u z))) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (1:ℝ) z).congr_of_eventuallyEq (hev.mono fun w hw => (hrel _ hw).1)
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hc.unique h2)
  simpa [Function.comp_def] using this

theorem cr_at (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hdb : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
      dt (fun z => aCoord H (u z)) z = -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) := by
  obtain ⟨-, -, -, hrel, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  simp only [JHolomorphic.dbarJ] at hdb
  have hx : H (proj H (u z)) = 1 := (hrel _ hz).1
  have hyeq : u z = Real.exp (2 * aCoord H (u z)) • proj H (u z) := (hrel _ hz).2
  obtain ⟨hJA, hJL⟩ := jtilde_AL H hH J hJ (u z) hx (fderiv ℝ u z Complex.I)
  have hfu := fderiv_u_at H hH J hJ u z hdu hz
  have hAw := dH_w_at H hH J hJ u z hdu hz
  set y := u z with hy
  set x := proj H y with hxdef
  set e := Real.exp (2 * aCoord H y) with he
  set r := scaleToS H y with hr
  have hre : r * e = 1 := by rw [he, exp_aCoord, ← hr, mul_inv_cancel₀ (scaleToS_pos H y).ne']
  have hrpos : 0 < r := scaleToS_pos H y
  have hepos : 0 < e := Real.exp_pos _
  have hAx : 0 < fderiv ℝ H x x := hH.2.2 x hx
  have hLx : liouvilleCLM x x = 0 := by rw [liouvilleCLM_apply, liouville, omega0_self]; simp
  have hAy : fderiv ℝ H x y = e * fderiv ℝ H x x := by
    conv_lhs => rw [hyeq]
    rw [map_smul, smul_eq_mul]
  set as := fderiv ℝ (fun z => aCoord H (u z)) z 1
  set at' := fderiv ℝ (fun z => aCoord H (u z)) z Complex.I
  set ws := fderiv ℝ (fun z => proj H (u z)) z 1
  set wt := fderiv ℝ (fun z => proj H (u z)) z Complex.I
  have e1 := congrArg (fderiv ℝ H x) hdb
  have e2 := congrArg (liouvilleCLM x) hdb
  rw [map_add, hJA, map_zero] at e1
  rw [map_add, hJL, map_zero] at e2
  rw [hfu 1, hfu Complex.I] at e1 e2
  simp only [map_add, map_smul, smul_eq_mul, hLx, hAw, hAy] at e1 e2
  simp only [ds, dt, ← liouvilleCLM_apply]
  change as = (liouvilleCLM x) wt ∧ at' = -(liouvilleCLM x) ws
  have hAx' := hAx.ne'
  constructor
  · have : 2 * e * fderiv ℝ H x x * (as - r * e * liouvilleCLM x wt) = 0 := by linear_combination e1
    rw [hre, one_mul] at this
    have h3 : 2 * e * fderiv ℝ H x x ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp this).resolve_left h3]
  · have k : r / (2 * fderiv ℝ H x x) * (e * (2 * at') * fderiv ℝ H x x + e * 0) * r⁻¹ = e * at' := by
      field_simp; ring
    have : e * (liouvilleCLM x ws + at') = 0 := by
      have := e2; simp only [mul_zero, zero_add, add_zero] at this k ⊢; linear_combination this - k
    linarith [(mul_eq_zero.mp this).resolve_left hepos.ne']

end BPHL

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ)
    (hdu : DifferentiableAt ℝ u z) (hz : u z ≠ 0)
    (hhol : JHolomorphic.dbarJ (Jtilde H J) u z = 0) :
    ds (fun z => aCoord H (u z)) z = liouville (proj H (u z)) (dt (fun z => proj H (u z)) z) ∧
      dt (fun z => aCoord H (u z)) z =
        -liouville (proj H (u z)) (ds (fun z => proj H (u z)) z) :=
  BPHL.cr_at H hH J hJ u z hdu hz hhol
