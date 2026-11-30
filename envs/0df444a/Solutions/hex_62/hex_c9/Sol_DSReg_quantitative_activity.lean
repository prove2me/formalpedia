-- Prove2me | solution 1 for DSReg.quantitative_activity
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:16:09.597132+00:00
-- url     : https://prove2.me/submissions/4a269c4a-fa30-44e5-844b-336a0daefd76

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → Fin p → ℝ) (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z)
    (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (hfnc : FunctionalNoCancellation μ (depJac g))
    (M : ℝ) (hM : ∀ᵐ z ∂μ, ∀ r, vecNorm (fun i => depJac g z r i) ≤ M)
    (r : Fin p) (hr : (activeRow μ (depJac g) r).Nonempty)
    (c : Fin d → ℝ) (hc : ∀ i, i ∉ activeRow μ (depJac g) r → c i = 0) (hc1 : vecNorm c ≤ 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t < sigmaRow μ (depJac g) r * vecNorm c) :
    (sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 - t ^ 2) / M ^ 2 ≤
        (μ {z | t < |∑ i, c i * depJac g z r i|}).toReal ∧
      0 < (sigmaRow μ (depJac g) r ^ 2 * vecNorm c ^ 2 - t ^ 2) / M ^ 2 := by
  classical
  let D := depJac g
  let f := fun z => ∑ i, c i * D z r i
  have norm_sq (v : Fin d → ℝ) : vecNorm v ^ 2 = ∑ i, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have point : ∀ᵐ z ∂μ, |f z| ≤ M := by
    filter_upwards [hM] with z hz
    have hb := hz r
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => D z r i)
    rw [← norm_sq, ← norm_sq] at hcs
    have hcn : 0 ≤ vecNorm c := Real.sqrt_nonneg _
    have hdn : 0 ≤ vecNorm (fun i => D z r i) := Real.sqrt_nonneg _
    have hm : vecNorm c * vecNorm (fun i => D z r i) ≤ M :=
      (mul_le_of_le_one_left hdn hc1).trans hb
    apply le_of_sq_le_sq _ (hdn.trans hb)
    rw [sq_abs]
    exact hcs.trans (by nlinarith [sq_le_sq' (by nlinarith [mul_nonneg hcn hdn]) hm])
  have mf : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.mul (hmeas r i)
  let T := {z | t < |f z|}
  have mt : MeasurableSet T := measurableSet_lt measurable_const mf.abs
  have major : ∀ᵐ z ∂μ, f z ^ 2 ≤ t ^ 2 + T.indicator (fun _ => M ^ 2) z := by
    filter_upwards [point] with z hz
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h]
      nlinarith [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2, sq_nonneg t]
    · rw [Set.indicator_of_notMem h, add_zero]
      have ht' : |f z| ≤ t := le_of_not_gt h
      nlinarith [sq_le_sq' (abs_le.mp ht').1 (abs_le.mp ht').2]
  have ig : Integrable (fun z => t ^ 2 + T.indicator (fun _ => M ^ 2) z) μ :=
    (integrable_const _).add ((integrable_const _).indicator mt)
  have iff' : Integrable (fun z => f z ^ 2) μ := ig.mono' (mf.pow_const 2).aestronglyMeasurable
    (by filter_upwards [major] with z hz; simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hz)
  have upper := integral_mono_ae iff' ig major
  rw [integral_add (integrable_const _) ((integrable_const _).indicator mt), integral_const,
    integral_indicator mt, setIntegral_const] at upper
  let q := fun (v : Fin d → ℝ) => ∑ i, ∑ j, v i * rowGram μ D r i j * v j
  have bound_entry (z) (i : Fin d) : |D z r i| ≤ vecNorm (fun k => D z r k) :=
    Real.abs_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (D z r k)) (Finset.mem_univ i))
  have prodInt (i j) : Integrable (fun z => D z r i * D z r j) μ := by
    apply Integrable.mono' (g := fun _ => M * M) (integrable_const _) ((hmeas r i).mul (hmeas r j)).aestronglyMeasurable
    filter_upwards [hM] with z hz
    change |D z r i * D z r j| ≤ M * M
    rw [abs_mul]
    exact mul_le_mul ((bound_entry z i).trans (hz r)) ((bound_entry z j).trans (hz r)) (abs_nonneg _) ((abs_nonneg _).trans ((bound_entry z i).trans (hz r)))
  have gram (v : Fin d → ℝ) : q v = ∫ z, (∑ i, v i * D z r i)^2 ∂μ := by
    let F := fun i j z => v i * (D z r i * D z r j) * v j
    have it (i j) : Integrable (F i j) μ := ((prodInt i j).const_mul _).mul_const _
    have expand (z) : (∑ i, v i * D z r i)^2 = ∑ i, ∑ j, F i j z := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F]
      ring
    simp_rw [expand]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => it i j)]
    unfold q
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => it i j)]
    simp [F,rowGram,integral_mul_const,integral_const_mul]
  have lower : sigmaRow μ D r ^ 2 * vecNorm c ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
    let v := fun i => c i / vecNorm c
    have hn : 0 < vecNorm c := by
      have := Real.sqrt_nonneg (∑ i, c i ^ 2)
      by_contra! h
      have e : vecNorm c = 0 := le_antisymm h this
      simp [e] at ht
      linarith
    have unit : vecNorm v = 1 := by
      change Real.sqrt (∑ i, (c i / vecNorm c) ^ 2) = 1
      simp only [div_pow, ← Finset.sum_div]
      rw [← norm_sq c, div_self (pow_ne_zero _ hn.ne'), Real.sqrt_one]
    let u : {u : Fin d → ℝ // (∀ i, i ∉ activeRow μ D r → u i = 0) ∧ vecNorm u = 1} :=
      ⟨v, fun i hi => by simp [v,hc i hi], unit⟩
    let I := {u : Fin d → ℝ // (∀ i, i ∉ activeRow μ D r → u i = 0) ∧ vecNorm u = 1}
    letI : Nonempty I := ⟨u⟩
    have qpos (w : I) : 0 ≤ q w.val := (gram _).symm ▸ integral_nonneg fun _ => sq_nonneg _
    have bdd : BddBelow (Set.range (fun w : I => q w.val)) := ⟨0,fun x ⟨w,h⟩ => h ▸ qpos w⟩
    have lowerUnit : sigmaRow μ D r ^ 2 ≤ q u.val := by
      change (Real.sqrt (⨅ w : I, q w.val)) ^ 2 ≤ _
      rw [Real.sq_sqrt (le_ciInf qpos)]
      exact ciInf_le bdd u
    have scale : q u.val * vecNorm c ^ 2 = q c := by
      dsimp [q,u,v]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hn.ne']
    rw [← gram c, ← scale]
    exact mul_le_mul_of_nonneg_right lowerUnit (sq_nonneg _)
  have pos : 0 < sigmaRow μ D r ^ 2 * vecNorm c ^ 2 - t ^ 2 := by
    nlinarith [mul_self_lt_mul_self ht0 ht]
  simp [Measure.real, smul_eq_mul] at upper
  have hm2 : 0 < M ^ 2 := by
    by_contra! hh
    have he := le_antisymm hh (sq_nonneg M)
    rw [he, mul_zero, add_zero] at upper
    linarith
  exact ⟨(div_le_iff₀ hm2).mpr (by linarith), div_pos pos hm2⟩

end DSReg
