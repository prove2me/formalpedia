-- Prove2me | solution 1 for Arxiv1803_10134.greenMatrix_eigenvalue_im_pos
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T21:14:08.991148+00:00
-- url     : https://prove2.me/submissions/35bbefd8-ad4a-459e-9881-f3d357dcd1a1

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic
import Theorems.hex_ce.hex_3a.Thm_Arxiv1803_10134_foldy_lax_vector_form

open Complex MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open Arxiv1803_10134

/-!
### Part 1: Explicit 3D Orthonormal Frame & Orthogonal Map
-/

private noncomputable def mkSpace (x y z : ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

private lemma mkSpace_apply (x y z : ℝ) :
    mkSpace x y z 0 = x ∧ mkSpace x y z 1 = y ∧ mkSpace x y z 2 = z := by
  refine ⟨rfl, rfl, rfl⟩

private lemma space_inner_eq (a b : Space) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma space_norm_sq_eq (a : Space) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, space_inner_eq]
  ring

private lemma exists_orthonormal_frame (e : Space) (he : ‖e‖ = 1) :
    ∃ (u v : Space), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, e⟫ = 0 ∧ ⟪v, e⟫ = 0 ∧ ⟪u, v⟫ = 0 := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 := by
    rw [← space_norm_sq_eq, he, one_pow]
  have hu0 : ∃ a : Space, ‖a - ⟪a, e⟫ • e‖ ≠ 0 := by
    by_cases h0 : e 0 ^ 2 ≤ 1 / 2
    · refine ⟨mkSpace 1 0 0, ?_⟩
      intro hzero
      have hsq : ‖mkSpace 1 0 0 - ⟪mkSpace 1 0 0, e⟫ • e‖ ^ 2 = 0 := by rw [hzero]; norm_num
      rw [space_norm_sq_eq] at hsq
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, space_inner_eq,
        mkSpace_apply] at hsq
      nlinarith
    · refine ⟨mkSpace 0 1 0, ?_⟩
      intro hzero
      have hsq : ‖mkSpace 0 1 0 - ⟪mkSpace 0 1 0, e⟫ • e‖ ^ 2 = 0 := by rw [hzero]; norm_num
      rw [space_norm_sq_eq] at hsq
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, space_inner_eq,
        mkSpace_apply] at hsq
      nlinarith
  rcases hu0 with ⟨a, ha⟩
  set u0 : Space := a - ⟪a, e⟫ • e
  have hu0_pos : 0 < ‖u0‖ := lt_of_le_of_ne (norm_nonneg u0) (Ne.symm ha)
  set u : Space := ‖u0‖⁻¹ • u0
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0_pos.le), inv_mul_cancel₀ hu0_pos.ne']
  have hu_orth : ⟪u, e⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real]
    have h0 : ⟪u0, e⟫ = 0 := by
      dsimp [u0]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, sub_self]
    rw [h0, mul_zero]
  set v : Space := mkSpace (e 1 * u 2 - e 2 * u 1) (e 2 * u 0 - e 0 * u 2) (e 0 * u 1 - e 1 * u 0)
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← space_norm_sq_eq, hu_norm, one_pow]
  have hue : u 0 * e 0 + u 1 * e 1 + u 2 * e 2 = 0 := by rwa [← space_inner_eq]
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by
    rw [space_norm_sq_eq]
    simp only [v, mkSpace_apply]
    nlinarith [sq_nonneg (u 0 * e 0 + u 1 * e 1 + u 2 * e 2)]
  have hv_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have hve : ⟪v, e⟫ = 0 := by
    rw [space_inner_eq]; simp only [v, mkSpace_apply]; ring
  have huv : ⟪u, v⟫ = 0 := by
    rw [space_inner_eq]; simp only [v, mkSpace_apply]; ring
  exact ⟨u, v, hu_norm, hv_norm, hu_orth, hve, huv⟩

private noncomputable def frameIsometry (u v e : Space)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    (hue : ⟪u, e⟫ = 0) (hve : ⟪v, e⟫ = 0) (huv : ⟪u, v⟫ = 0) :
    Space ≃ₗᵢ[ℝ] Space := by
  let fwd : Space →ₗ[ℝ] Space :=
    { toFun := fun w => w 0 • u + w 1 • v + w 2 • e
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let inv : Space →ₗ[ℝ] Space :=
    { toFun := fun x => mkSpace ⟪x, u⟫ ⟪x, v⟫ ⟪x, e⟫
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mkSpace, inner_add_left]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mkSpace, inner_smul_left] }
  have hleft : ∀ w : Space, inv (fwd w) = w := by
    intro w
    have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, hue]
    have hev : ⟪e, v⟫ = 0 := by rw [real_inner_comm, hve]
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
    ext i
    fin_cases i
    · simp [inv, fwd, mkSpace, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hvu, heu]
    · simp [inv, fwd, mkSpace, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv, huv, hev]
    · simp [inv, fwd, mkSpace, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he, hue, hve]
  have hnorm : ∀ w : Space, ‖fwd w‖ = ‖w‖ := by
    intro w
    have hsq : ‖fwd w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, space_norm_sq_eq]
      dsimp [fwd]
      have heu : ⟪e, u⟫ = 0 := by rw [real_inner_comm, hue]
      have hev : ⟪e, v⟫ = 0 := by rw [real_inner_comm, hve]
      have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hv, he, hue, hve, huv, heu, hev, hvu]
      ring
    nlinarith [norm_nonneg (fwd w), norm_nonneg w]
  have hright : ∀ x : Space, fwd (inv x) = x := by
    intro x
    have hinj : Function.Injective fwd := by
      intro w1 w2 h
      have h0 : ‖fwd (w1 - w2)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
      rw [hnorm] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hsurj : Function.Surjective fwd := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨w, rfl⟩ := hsurj x
    rw [hleft w]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hright) (LinearMap.ext hleft)
      norm_map' := hnorm }

private lemma continuousOn_unitVec :
    ContinuousOn (fun w : Space => ‖w‖⁻¹ • w) ({0}ᶜ : Set Space) :=
  (continuous_norm.continuousOn.inv₀ (fun _ hw => norm_ne_zero_iff.mpr hw)).smul continuousOn_id

private lemma eq_zero_of_continuousOn_of_ae_zero {f : Space → ℝ}
    (hcont : ContinuousOn f ({0}ᶜ : Set Space)) (hae : f =ᵐ[volume] 0)
    {u : Space} (hu : u ≠ 0) : f u = 0 := by
  by_contra hne
  have hopen : IsOpen ({w : Space | w ≠ 0 ∧ f w ≠ 0}) := by
    have h1 : IsOpen ({0}ᶜ : Set Space) := isClosed_singleton.isOpen_compl
    have h2 : ContinuousOn f ({0}ᶜ) := hcont
    rw [Metric.isOpen_iff]
    intro x hx
    have hcat : ContinuousAt f x := h2.continuousAt (h1.mem_nhds hx.1)
    have hball_nz : {w : Space | f w ≠ 0} ∈ 𝓝 x :=
      hcat.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2)
    have hmem : {w : Space | w ≠ 0 ∧ f w ≠ 0} ∈ 𝓝 x :=
      Filter.inter_mem (h1.mem_nhds hx.1) hball_nz
    exact Metric.mem_nhds_iff.mp hmem
  have hpos : 0 < volume {w : Space | w ≠ 0 ∧ f w ≠ 0} :=
    hopen.measure_pos volume ⟨u, hu, hne⟩
  have hzero : volume {w : Space | w ≠ 0 ∧ f w ≠ 0} = 0 :=
    measure_mono_null (fun w hw => hw.2) (ae_iff.mp hae)
  exact hpos.ne' hzero

/-!
### Part 2: Gaussian Spherical Average on `ℝ³`
-/

private noncomputable def gaussZ : ℝ := ∫ w : Space, Real.exp (-‖w‖ ^ 2)

private noncomputable def gaussCG : ℝ := ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-z ^ 2)

private noncomputable def sphAvg (f : Space → ℂ) : ℂ :=
  ((gaussZ : ℝ) : ℂ)⁻¹ * ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * f (‖w‖⁻¹ • w)

private noncomputable def spaceEquivProd : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow)))

private lemma volume_preserving_spaceEquivProd :
    MeasurePreserving spaceEquivProd volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow)) volume volume :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

private lemma spaceEquivProd_symm_coords (z x y : ℝ) :
    spaceEquivProd.symm (z, (x, y)) 0 = x ∧
    spaceEquivProd.symm (z, (x, y)) 1 = y ∧
    spaceEquivProd.symm (z, (x, y)) 2 = z := by
  refine ⟨?_, ?_, ?_⟩
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z (MeasurableEquiv.finTwoArrow.symm (x, y)) 0 = x
    have h0 : (0 : Fin 3) = (2 : Fin 3).succAbove 0 := rfl
    rw [h0, Fin.insertNth_apply_succAbove]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z (MeasurableEquiv.finTwoArrow.symm (x, y)) 1 = y
    have h1 : (1 : Fin 3) = (2 : Fin 3).succAbove 1 := rfl
    rw [h1, Fin.insertNth_apply_succAbove]; rfl
  · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z (MeasurableEquiv.finTwoArrow.symm (x, y)) 2 = z
    exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => ℝ) 2 z _

private lemma integrable_exp_neg_norm_sq :
    Integrable (fun w : Space => Real.exp (-‖w‖ ^ 2)) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hprod : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      Real.exp (-p.1 ^ 2) * (Real.exp (-p.2.1 ^ 2) * Real.exp (-p.2.2 ^ 2))) volume :=
    h1.mul_prod (h1.mul_prod h1)
  have hcomp := (volume_preserving_spaceEquivProd.integrable_comp_emb
    spaceEquivProd.measurableEmbedding).mpr hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [Function.comp_apply]
  have hc := spaceEquivProd_symm_coords (spaceEquivProd w).1 (spaceEquivProd w).2.1 (spaceEquivProd w).2.2
  rw [MeasurableEquiv.symm_apply_apply] at hc
  rw [space_norm_sq_eq, hc.1, hc.2.1, hc.2.2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_gauss_mul_bounded {g : Space → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ w ∂volume, ‖g w‖ ≤ M) :
    Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) * g w) volume := by
  refine (integrable_exp_neg_norm_sq.const_mul M).mono ?_ ?_
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul hg_meas
  · filter_upwards [hbound] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

private lemma integrable_z_sq_exp :
    Integrable (fun z : ℝ => z ^ 2 * Real.exp (-z ^ 2)) volume := by
  have hexp : Integrable (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hexp.const_mul 2).mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_pos (Real.exp_pos _),
    Real.norm_of_nonneg (by positivity)]
  have hle : z ^ 2 / 2 ≤ Real.exp (z ^ 2 / 2) := by
    have := Real.add_one_le_exp (z ^ 2 / 2)
    linarith
  have hpos : 0 < Real.exp (-z ^ 2) := Real.exp_pos _
  have h1 : z ^ 2 * Real.exp (-z ^ 2) ≤ 2 * Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2) := by
    nlinarith
  have h2 : Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2) = Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma integrableOn_z_sq_exp_Ioi :
    IntegrableOn (fun z : ℝ => z ^ 2 * Real.exp (-z ^ 2)) (Set.Ioi 0) volume :=
  integrable_z_sq_exp.integrableOn

private lemma gaussCG_pos : 0 < gaussCG := by
  unfold gaussCG
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  have hle1 : ∫ z in Set.Icc (1 : ℝ) 2, Real.exp (-4) ≤
      ∫ z in Set.Icc (1 : ℝ) 2, z ^ 2 * Real.exp (-z ^ 2) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_z_sq_exp_Ioi.mono_set hsub) measurableSet_Icc fun z hz => ?_
    have hz1 : 1 ≤ z ^ 2 := by nlinarith [hz.1]
    have hz2 : -4 ≤ -z ^ 2 := by nlinarith [hz.1, hz.2]
    calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
      _ ≤ z ^ 2 * Real.exp (-z ^ 2) :=
          mul_le_mul hz1 (Real.exp_le_exp.mpr hz2) (Real.exp_pos _).le (by positivity)
  have hle2 : ∫ z in Set.Icc (1 : ℝ) 2, z ^ 2 * Real.exp (-z ^ 2) ≤
      ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-z ^ 2) :=
    setIntegral_mono_set integrableOn_z_sq_exp_Ioi
      (Filter.Eventually.of_forall fun z => by positivity) (Filter.Eventually.of_forall hsub)
  have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-4) = Real.exp (-4) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hpos : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

private lemma gaussian_sph_avg_z_raw (φ : ℝ → ℂ) (hφ : Continuous φ) :
    ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * φ (w 2 / ‖w‖) =
      ((2 * Real.pi * gaussCG : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..1, φ u := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨M, hM_bound⟩ := hcomp.exists_bound_of_continuousOn hφ.continuousOn
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hφ_bd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖φ u‖ ≤ M' := fun u hu =>
    (hM_bound u hu).trans (le_max_left M 0)
  have hpos_half : ∀ ψ : ℝ → ℂ, Continuous ψ →
      ∫ z in Set.Ioi (0 : ℝ),
        (Real.exp (-z ^ 2) : ℂ) *
          ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
            ψ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) =
      ((2 * Real.pi * gaussCG : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1, ψ u := by
    intro ψ hψ
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ.continuousOn
    set B : ℝ := max Mψ 0
    have hB0 : 0 ≤ B := le_max_right _ _
    have hψ_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖ψ u‖ ≤ B := fun u hu =>
      (hMψ u hu).trans (le_max_left _ _)
    have hpolar' : ∀ z : ℝ, 0 < z →
        ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
          ψ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) =
        ((2 * Real.pi : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ) *
          ∫ ρ in Set.Ioi (0 : ℝ),
            ((ρ * Real.exp (-(z ^ 2 * ρ ^ 2)) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) := by
      intro z hz
      rw [← integral_comp_polarCoord_symm]
      have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          p.1 • ((Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) : ℂ) *
            ψ (z / Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + z ^ 2))) =
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
            (((p.1 * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) * ψ (z / Real.sqrt (p.1 ^ 2 + z ^ 2))) * (1 : ℂ) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
        have hcs : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
          simp only [polarCoord_symm_apply]
          have := Real.cos_sq_add_sin_sq p.2
          nlinarith
        rw [hcs, Complex.real_smul]
        push_cast
        ring
      change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _ = _
      rw [hcongr]
      have hprod_mul := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (s := Set.Ioi (0 : ℝ)) (t := Set.Ioo (-Real.pi) Real.pi)
        (fun r : ℝ => ((r * Real.exp (-r ^ 2) : ℝ) : ℂ) * ψ (z / Real.sqrt (r ^ 2 + z ^ 2)))
        (fun _ : ℝ => (1 : ℂ))
      rw [Measure.volume_eq_prod, hprod_mul]
      have hlen : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo, Complex.real_smul, mul_one,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        push_cast; ring
      rw [hlen]
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun r : ℝ => ((r * Real.exp (-r ^ 2) : ℝ) : ℂ) * ψ (z / Real.sqrt (r ^ 2 + z ^ 2))) 0 hz
      rw [mul_zero] at hsub
      have hscale : ∫ r in Set.Ioi (0 : ℝ),
          ((r * Real.exp (-r ^ 2) : ℝ) : ℂ) * ψ (z / Real.sqrt (r ^ 2 + z ^ 2)) =
          ((z ^ 2 : ℝ) : ℂ) * ∫ ρ in Set.Ioi (0 : ℝ),
            ((ρ * Real.exp (-(z ^ 2 * ρ ^ 2)) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) := by
        have hsub' : ∫ r in Set.Ioi (0 : ℝ),
            ((r * Real.exp (-r ^ 2) : ℝ) : ℂ) * ψ (z / Real.sqrt (r ^ 2 + z ^ 2)) =
            (z : ℂ) * ∫ ρ in Set.Ioi (0 : ℝ),
              (((z * ρ) * Real.exp (-(z * ρ) ^ 2) : ℝ) : ℂ) *
                ψ (z / Real.sqrt ((z * ρ) ^ 2 + z ^ 2)) := by
          have := congr_arg (fun c : ℂ => (z : ℂ) * c) hsub
          rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz.ne',
            Complex.ofReal_one, one_mul] at this
          exact this.symm
        rw [hsub', ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
        have hsqrt : Real.sqrt ((z * ρ) ^ 2 + z ^ 2) = z * Real.sqrt (ρ ^ 2 + 1) := by
          have hfac : (z * ρ) ^ 2 + z ^ 2 = z ^ 2 * (ρ ^ 2 + 1) := by ring
          rw [hfac, Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
        rw [hsqrt]
        have harg : z / (z * Real.sqrt (ρ ^ 2 + 1)) = 1 / Real.sqrt (ρ ^ 2 + 1) := by
          field_simp [hz.ne']
        rw [harg]
        have hexp : -((z * ρ) ^ 2) = -(z ^ 2 * ρ ^ 2) := by ring
        rw [hexp]
        push_cast
        ring
      rw [hscale]
      ring
    have hstep1 : ∫ z in Set.Ioi (0 : ℝ),
        (Real.exp (-z ^ 2) : ℂ) *
          ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
            ψ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ z in Set.Ioi (0 : ℝ), ∫ ρ in Set.Ioi (0 : ℝ),
          ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [hpolar' z hz, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
      have hexp : Real.exp (-z ^ 2) * Real.exp (-(z ^ 2 * ρ ^ 2)) = Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : (Real.exp (-z ^ 2) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * ((z ^ 2 : ℝ) : ℂ)) *
          (((ρ * Real.exp (-(z ^ 2 * ρ ^ 2)) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1))) =
          ((2 * Real.pi : ℝ) : ℂ) * (((z ^ 2 * ρ * (Real.exp (-z ^ 2) * Real.exp (-(z ^ 2 * ρ ^ 2))) : ℝ) : ℂ) *
            ψ (1 / Real.sqrt (ρ ^ 2 + 1))) := by
        push_cast; ring
      rw [h1, hexp]
    have hcont_uncurry : Continuous (Function.uncurry fun z ρ : ℝ =>
        ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1))) := by
      refine Continuous.mul (Complex.continuous_ofReal.comp (by fun_prop)) ?_
      exact hψ.comp (Continuous.div continuous_const
        (Real.continuous_sqrt.comp (by fun_prop)) (fun p => (Real.sqrt_pos.mpr (by positivity)).ne'))
    have htonelli : Integrable (Function.uncurry fun z ρ : ℝ =>
        ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine ⟨hcont_uncurry.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      set μprod := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))
      have hle : ∫⁻ p,
          ‖((p.1 ^ 2 * p.2 * Real.exp (-(p.1 ^ 2 * (1 + p.2 ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (p.2 ^ 2 + 1))‖ₑ ∂μprod ≤
          ∫⁻ p, ENNReal.ofReal (B * (p.1 ^ 2 * p.2 * Real.exp (-(p.1 ^ 2 * (1 + p.2 ^ 2))))) ∂μprod := by
        refine lintegral_mono_ae ?_
        have hae : ∀ᵐ p ∂μprod, 0 < p.1 ∧ 0 < p.2 := by
          refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => 0 < p.1 ∧ 0 < p.2)
            (measurableSet_Ioi.prod measurableSet_Ioi)).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
          exact ⟨hz, hρ⟩
        filter_upwards [hae] with p hp
        rcases hp with ⟨hp1, hp2⟩
        have hsqrt1 : 1 ≤ Real.sqrt (p.2 ^ 2 + 1) := by rw [Real.one_le_sqrt]; nlinarith
        have harg_mem : 1 / Real.sqrt (p.2 ^ 2 + 1) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ hsqrt1 (by positivity)⟩
        have hbd := hψ_bd _ harg_mem
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left hbd (by positivity))
      refine lt_of_le_of_lt hle ?_
      dsimp only [μprod]
      have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (B * (p.1 ^ 2 * p.2 * Real.exp (-(p.1 ^ 2 * (1 + p.2 ^ 2))))))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable.aemeasurable
      rw [lintegral_prod_symm _ hmeas]
      have hinner : ∀ ρ : ℝ, 0 < ρ →
          ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (B * (z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))))) =
          ENNReal.ofReal (B * gaussCG * (ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3)) := by
        intro ρ hρ
        have hs : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hint_z : IntegrableOn (fun z : ℝ => B * (z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))))) (Set.Ioi 0) volume := by
          have hcomp : IntegrableOn (fun z : ℝ => (Real.sqrt (1 + ρ ^ 2) * z) ^ 2 * Real.exp (-(Real.sqrt (1 + ρ ^ 2) * z) ^ 2)) (Set.Ioi 0) volume :=
            (integrable_z_sq_exp.comp_mul_left' hs.ne').integrableOn
          refine IntegrableOn.congr_fun (hcomp.const_mul (B * ρ / (1 + ρ ^ 2))) (fun z _ => ?_) measurableSet_Ioi
          have hsq : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
          have hden : 1 + ρ ^ 2 ≠ 0 := by positivity
          have : (Real.sqrt (1 + ρ ^ 2) * z) ^ 2 = z ^ 2 * (1 + ρ ^ 2) := by rw [mul_pow, hsq]; ring
          rw [this]
          field_simp [hden]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_z (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz; positivity)]
        congr 1
        have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun w : ℝ => w ^ 2 * Real.exp (-w ^ 2)) 0 hs
        rw [mul_zero] at hsub
        have hval : ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) =
            gaussCG / (Real.sqrt (1 + ρ ^ 2)) ^ 3 := by
          have h1 : ∫ z in Set.Ioi (0 : ℝ), (Real.sqrt (1 + ρ ^ 2) * z) ^ 2 *
              Real.exp (-(Real.sqrt (1 + ρ ^ 2) * z) ^ 2) =
              (Real.sqrt (1 + ρ ^ 2)) ^ 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            ring_nf
          rw [h1] at hsub
          unfold gaussCG
          have hs3 : Real.sqrt (1 + ρ ^ 2) ≠ 0 := hs.ne'
          have h2 : (Real.sqrt (1 + ρ ^ 2)) ^ 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) =
              (Real.sqrt (1 + ρ ^ 2))⁻¹ * ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * Real.exp (-w ^ 2) := by
            simpa [smul_eq_mul] using hsub
          have := congr_arg (fun t => t / (Real.sqrt (1 + ρ ^ 2)) ^ 2) h2
          rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hs3)] at this
          rw [this]
          field_simp [hs3]
        have hpull : ∫ z in Set.Ioi (0 : ℝ), B * (z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2)))) =
            (B * ρ) * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun z _ => by ring
        rw [hpull, hval]
        ring
      have houter : ∫⁻ ρ in Set.Ioi (0 : ℝ),
          ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (B * (z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))))) =
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (B * gaussCG * (ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => hinner ρ hρ
      rw [houter]
      have hrho_int : IntegrableOn (fun ρ : ℝ => ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3) (Set.Ioi 0) volume := by
        have hderiv : ∀ ρ ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2)))
            (ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3) ρ := by
          intro ρ _
          have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (0 + 2 * ρ ^ 1) ρ :=
            (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_pow 2 ρ)
          have h2 := h1.sqrt (by positivity)
          have h3 := (hasDerivAt_const ρ (1 : ℝ)).div h2 (Real.sqrt_pos.mpr (by positivity)).ne'
          exact h3.neg.congr_deriv (by
            have hs : Real.sqrt (1 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hs]; ring)
        have hlim : Tendsto (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x ^ 2)) atTop atTop := by
            refine tendsto_atTop_mono (fun x => ?_) tendsto_id
            change x ≤ Real.sqrt (1 + x ^ 2)
            by_cases hx : 0 ≤ x
            · exact (Real.sqrt_sq hx).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
            · linarith [Real.sqrt_nonneg (1 + x ^ 2)]
          have h2 : Tendsto (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) atTop (𝓝 (-0)) :=
            ((tendsto_inv_atTop_zero.comp h1).congr fun x => by simp [one_div]).neg
          simpa using h2
        have hcont_g : Continuous (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) :=
          (Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop))
            (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')).neg
        exact integrableOn_Ioi_deriv_of_nonneg hcont_g.continuousWithinAt
          (fun x (hx : (0 : ℝ) < x) => hderiv x hx.le) (fun x (hx : (0 : ℝ) < x) => by positivity) hlim
      have hfin := (hrho_int.const_mul (B * gaussCG)).hasFiniteIntegral
      refine lt_of_eq_of_lt ?_ hfin
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : (0 : ℝ) < ρ) => ?_
      have hcg := gaussCG_pos
      rw [Real.enorm_eq_ofReal (by positivity)]
    rw [hstep1, MeasureTheory.integral_integral_swap htonelli]
    have hinner_C : ∀ ρ : ℝ, 0 < ρ →
        ∫ z in Set.Ioi (0 : ℝ),
          ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) =
        (gaussCG : ℂ) * (((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1))) := by
      intro ρ hρ
      have hs : 0 < Real.sqrt (1 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpull : ∫ z in Set.Ioi (0 : ℝ),
          ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) =
          ((ρ : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1))) *
            ((∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) := by
        have hof : ∫ z in Set.Ioi (0 : ℝ), ((z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) =
            ((∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) :=
          integral_ofReal (𝕜 := ℂ) (f := fun z : ℝ => z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))))
            (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        rw [← hof, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ => by push_cast; ring
      have hval : ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) =
          gaussCG / (Real.sqrt (1 + ρ ^ 2)) ^ 3 := by
        have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun w : ℝ => w ^ 2 * Real.exp (-w ^ 2)) 0 hs
        rw [mul_zero] at hsub
        have h1 : ∫ z in Set.Ioi (0 : ℝ), (Real.sqrt (1 + ρ ^ 2) * z) ^ 2 *
            Real.exp (-(Real.sqrt (1 + ρ ^ 2) * z) ^ 2) =
            (Real.sqrt (1 + ρ ^ 2)) ^ 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring_nf
        rw [h1] at hsub
        unfold gaussCG
        have hs3 : Real.sqrt (1 + ρ ^ 2) ≠ 0 := hs.ne'
        have h2 : (Real.sqrt (1 + ρ ^ 2)) ^ 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) =
            (Real.sqrt (1 + ρ ^ 2))⁻¹ * ∫ w in Set.Ioi (0 : ℝ), w ^ 2 * Real.exp (-w ^ 2) := by
          simpa [smul_eq_mul] using hsub
        have := congr_arg (fun t => t / (Real.sqrt (1 + ρ ^ 2)) ^ 2) h2
        rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hs3)] at this
        rw [this]
        field_simp [hs3]
      rw [hpull, hval]
      push_cast
      ring
    have houter_eq : ∫ ρ in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ),
        ((z ^ 2 * ρ * Real.exp (-(z ^ 2 * (1 + ρ ^ 2))) : ℝ) : ℂ) * ψ (1 / Real.sqrt (ρ ^ 2 + 1)) =
        (gaussCG : ℂ) * ∫ ρ in Set.Ioi (0 : ℝ),
          ((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (1 + ρ ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [hinner_C ρ hρ, add_comm (ρ ^ 2) 1]
    rw [houter_eq]
    have hchange : ∫ ρ in Set.Ioi (0 : ℝ),
        ((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (1 + ρ ^ 2)) =
        ∫ u in (0 : ℝ)..1, ψ u := by
      have hint_ρ : IntegrableOn (fun ρ : ℝ =>
          ((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (1 + ρ ^ 2))) (Set.Ioi 0) volume := by
        have hderiv : ∀ ρ ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2)))
            (ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3) ρ := by
          intro ρ _
          have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (0 + 2 * ρ ^ 1) ρ :=
            (hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_pow 2 ρ)
          have h2 := h1.sqrt (by positivity)
          have h3 := (hasDerivAt_const ρ (1 : ℝ)).div h2 (Real.sqrt_pos.mpr (by positivity)).ne'
          exact h3.neg.congr_deriv (by
            have hs : Real.sqrt (1 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hs]; ring)
        have hlim : Tendsto (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x ^ 2)) atTop atTop := by
            refine tendsto_atTop_mono (fun x => ?_) tendsto_id
            change x ≤ Real.sqrt (1 + x ^ 2)
            by_cases hx : 0 ≤ x
            · exact (Real.sqrt_sq hx).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
            · linarith [Real.sqrt_nonneg (1 + x ^ 2)]
          have h2 : Tendsto (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) atTop (𝓝 (-0)) :=
            ((tendsto_inv_atTop_zero.comp h1).congr fun x => by simp [one_div]).neg
          simpa using h2
        have hcont_g : Continuous (fun x : ℝ => -(1 / Real.sqrt (1 + x ^ 2))) :=
          (Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop))
            (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')).neg
        have hreal := integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ)) hcont_g.continuousWithinAt
          (fun x (hx : (0 : ℝ) < x) => hderiv x hx.le) (fun x (hx : (0 : ℝ) < x) => by positivity) hlim
        have hcont_f : Continuous (fun ρ : ℝ =>
            ((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (1 + ρ ^ 2))) := by
          refine Continuous.mul (Complex.continuous_ofReal.comp
            (Continuous.div continuous_id ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
              (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'))) ?_
          exact hψ.comp (Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop))
            (fun x => (Real.sqrt_pos.mpr (by positivity)).ne'))
        refine (hreal.const_mul B).mono hcont_f.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
        have hsqrt1 : 1 ≤ Real.sqrt (1 + ρ ^ 2) := by rw [Real.one_le_sqrt]; nlinarith
        have harg : 1 / Real.sqrt (1 + ρ ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ hsqrt1 (by positivity)⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_bd _ harg) (by positivity)
      have hlim1 := intervalIntegral_tendsto_integral_Ioi 0 hint_ρ tendsto_id
      have hlim2 : Tendsto (fun R : ℝ => ∫ u in (1 / Real.sqrt (1 + R ^ 2))..1, ψ u)
          atTop (𝓝 (∫ u in (0 : ℝ)..1, ψ u)) := by
        have hcont : Continuous (fun a : ℝ => ∫ u in a..1, ψ u) := by
          have h := intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ))
            (fun a b => hψ.intervalIntegrable a b) 1
          have hneg : (fun a : ℝ => ∫ u in a..1, ψ u) = fun a => -(∫ u in (1 : ℝ)..a, ψ u) := by
            ext a; exact intervalIntegral.integral_symm 1 a
          rw [hneg]
          exact h.neg
        have hg : Tendsto (fun R : ℝ => 1 / Real.sqrt (1 + R ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x ^ 2)) atTop atTop := by
            refine tendsto_atTop_mono (fun x => ?_) tendsto_id
            change x ≤ Real.sqrt (1 + x ^ 2)
            by_cases hx : 0 ≤ x
            · exact (Real.sqrt_sq hx).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
            · linarith [Real.sqrt_nonneg (1 + x ^ 2)]
          exact (tendsto_inv_atTop_zero.comp h1).congr fun R => by simp [one_div]
        exact hcont.continuousAt.tendsto.comp hg
      have hsame : ∀ R : ℝ, 0 ≤ R →
          ∫ ρ in (0 : ℝ)..R, ((ρ / (Real.sqrt (1 + ρ ^ 2)) ^ 3 : ℝ) : ℂ) * ψ (1 / Real.sqrt (1 + ρ ^ 2)) =
          ∫ u in (1 / Real.sqrt (1 + R ^ 2))..1, ψ u := by
        intro R hR
        let g : ℝ → ℝ := fun x => 1 / Real.sqrt (1 + x ^ 2)
        let g' : ℝ → ℝ := fun x => -(x / (Real.sqrt (1 + x ^ 2)) ^ 3)
        have hcont_g : Continuous g :=
          Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop))
            (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')
        have hgd : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt g (g' x) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (0 + 2 * x ^ 1) x :=
            (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
          have h2 := h1.sqrt (by positivity)
          have h3 := (hasDerivAt_const x (1 : ℝ)).div h2 (Real.sqrt_pos.mpr (by positivity)).ne'
          exact h3.congr_deriv (by
            have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            dsimp [g']; field_simp [hs]; ring)
        have hcont_g' : Continuous g' :=
          (Continuous.div continuous_id ((Real.continuous_sqrt.comp (by fun_prop)).pow 3)
            (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')).neg
        have hsub := intervalIntegral.integral_deriv_smul_comp'' (a := 0) (b := R) (f := g) (f' := g')
          (g := ψ) hcont_g.continuousOn (fun x hx => (hgd x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt)
          hcont_g'.continuousOn hψ.continuousOn
        have hg0 : g 0 = 1 := by simp [g]
        rw [hg0, intervalIntegral.integral_symm (g R) 1] at hsub
        have hneg := congr_arg Neg.neg hsub
        rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
        rw [← hneg]
        refine intervalIntegral.integral_congr fun x _ => ?_
        dsimp [g, g']
        push_cast
        ring
      exact tendsto_nhds_unique hlim1 (hlim2.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
        exact (hsame R hR).symm))
    rw [hchange]
    push_cast
    ring
  have hcomp_int : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      (Real.exp (-p.1 ^ 2) : ℂ) * ((Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2)) : ℂ) *
        φ (p.1 / Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2)))) volume := by
    have h1 : Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) * φ (w 2 / ‖w‖)) volume := by
      refine integrable_gauss_mul_bounded ?_ hM'_nonneg ?_
      · have hcont : ContinuousOn (fun w : Space => φ (w 2 / ‖w‖)) ({0}ᶜ) :=
          hφ.comp_continuousOn ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousOn.div
            continuous_norm.continuousOn (fun w hw => norm_ne_zero_iff.mpr hw))
        have hae : AEStronglyMeasurable (fun w : Space => φ (w 2 / ‖w‖)) (volume.restrict ({0}ᶜ : Set Space)) :=
          hcont.aestronglyMeasurable (isClosed_singleton.isOpen_compl).measurableSet
        have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
            have : {w : Space | w ∉ ({0}ᶜ : Set Space)} = {0} := by ext w; simp
            rw [this]; exact measure_singleton (0 : Space)))
        rwa [hrest] at hae
      · filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
          have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
          rw [this]; exact measure_singleton (0 : Space))] with w hw
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hle : |w 2 / ‖w‖| ≤ 1 := by
          rw [abs_div, abs_of_pos hwpos, div_le_one hwpos]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 2
        exact hφ_bd _ (abs_le.mp hle)
    have h2 := (volume_preserving_spaceEquivProd.symm.integrable_comp_emb
      spaceEquivProd.symm.measurableEmbedding).mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply]
    have hc := spaceEquivProd_symm_coords p.1 p.2.1 p.2.2
    have hnorm : ‖spaceEquivProd.symm p‖ ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 := by
      rw [space_norm_sq_eq, hc.1, hc.2.1, hc.2.2]
    have hnorm_eq : ‖spaceEquivProd.symm p‖ = Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2) := by
      rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
    rw [hc.2.2, hnorm, hnorm_eq, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have h3d : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * φ (w 2 / ‖w‖) =
      ∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) *
        ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
          φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) := by
    rw [← volume_preserving_spaceEquivProd.symm.integral_comp spaceEquivProd.symm.measurableEmbedding]
    have hcongr : ∫ p : ℝ × (ℝ × ℝ),
        (Real.exp (-‖spaceEquivProd.symm p‖ ^ 2) : ℂ) * φ ((spaceEquivProd.symm p) 2 / ‖spaceEquivProd.symm p‖) =
        ∫ p : ℝ × (ℝ × ℝ), (Real.exp (-p.1 ^ 2) : ℂ) *
          ((Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2)) : ℂ) *
            φ (p.1 / Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have hc := spaceEquivProd_symm_coords p.1 p.2.1 p.2.2
      have hnorm : ‖spaceEquivProd.symm p‖ ^ 2 = p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 := by
        rw [space_norm_sq_eq, hc.1, hc.2.1, hc.2.2]
      have hnorm_eq : ‖spaceEquivProd.symm p‖ = Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2) := by
        rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      rw [hc.2.2, hnorm, hnorm_eq, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [hcongr, Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_const_mul]
  rw [h3d]
  have hz_int : Integrable (fun z : ℝ => (Real.exp (-z ^ 2) : ℂ) *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
        φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2))) volume := by
    have h := hcomp_int.integral_prod_left
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_const_mul]
  have hsplit : ∫ z : ℝ, (Real.exp (-z ^ 2) : ℂ) *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
        φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) =
      (∫ z in Set.Iio (0 : ℝ), (Real.exp (-z ^ 2) : ℂ) *
        ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
          φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2))) +
      (∫ z in Set.Ioi (0 : ℝ), (Real.exp (-z ^ 2) : ℂ) *
        ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
          φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2))) := by
    have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (by intro x hx; exact absurd (Set.mem_univ x) hx.2) measure_empty, ?_⟩
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : ℝ))
      by_contra hx0
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact hx.2 (Or.inl hlt)
      · exact hx.2 (Or.inr hgt)
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun x (h1 : x < 0) (h2 : 0 < x) => lt_asymm h1 h2
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj measurableSet_Ioi hz_int.integrableOn hz_int.integrableOn]
  rw [hsplit, hpos_half φ hφ]
  have hneg_half : ∫ z in Set.Iio (0 : ℝ), (Real.exp (-z ^ 2) : ℂ) *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
        φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) =
      ((2 * Real.pi * gaussCG : ℝ) : ℂ) * ∫ u in (-1 : ℝ)..0, φ u := by
    let F : ℝ → ℂ := fun z => (Real.exp (-z ^ 2) : ℂ) *
      ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
        φ (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2))
    have hcomp_neg : ∫ z in Set.Iio (0 : ℝ), F z = ∫ z in Set.Ioi (0 : ℝ), F (-z) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext z; simp [Set.mem_Iio, Set.mem_Ioi]
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding F (Set.Iio (0 : ℝ))).symm
    change ∫ z in Set.Iio (0 : ℝ), F z = _
    rw [hcomp_neg]
    have hrew : ∫ z in Set.Ioi (0 : ℝ), F (-z) =
        ∫ z in Set.Ioi (0 : ℝ), (Real.exp (-z ^ 2) : ℂ) *
        ∫ p : ℝ × ℝ, (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℂ) *
          (fun u => φ (-u)) (z / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      dsimp only [F]
      simp only [neg_sq, neg_div]
    rw [hrew, hpos_half (fun u => φ (-u)) (hφ.comp continuous_neg)]
    congr 1
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) φ
    simpa only [neg_zero] using h
  rw [hneg_half, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (hφ.intervalIntegrable (-1) 0) (hφ.intervalIntegrable 0 1)]

private lemma gaussZ_eq : gaussZ = 4 * Real.pi * gaussCG := by
  have h := gaussian_sph_avg_z_raw (fun _ => (1 : ℂ)) continuous_const
  simp only [mul_one, intervalIntegral.integral_const, Complex.real_smul] at h
  have hof := integral_ofReal (𝕜 := ℂ) (f := fun w : Space => Real.exp (-‖w‖ ^ 2)) (μ := volume)
  have h' : ((∫ w : Space, Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) =
      ((2 * Real.pi * gaussCG : ℝ) : ℂ) * ((1 - -1 : ℝ) : ℂ) := hof.symm.trans h
  have hre := congr_arg Complex.re h'
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  unfold gaussZ
  linarith

private lemma gaussZ_pos : 0 < gaussZ := by
  rw [gaussZ_eq]
  have := Real.pi_pos
  have := gaussCG_pos
  positivity

private lemma sphAvg_z_fun (φ : ℝ → ℂ) (hφ : Continuous φ) :
    sphAvg (fun u => φ (u 2)) = (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, φ u := by
  unfold sphAvg
  have hcongr : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * φ ((‖w‖⁻¹ • w) 2) =
      ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * φ (w 2 / ‖w‖) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hcongr, gaussian_sph_avg_z_raw φ hφ, gaussZ_eq, ← mul_assoc]
  congr 1
  have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcg : (gaussCG : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr gaussCG_pos.ne'
  push_cast
  field_simp [hne, hcg]
  ring

private lemma sphAvg_comp_isometry (Q : Space ≃ₗᵢ[ℝ] Space) (f : Space → ℂ) :
    sphAvg (fun u => f (Q u)) = sphAvg f := by
  unfold sphAvg
  congr 1
  have hmp := Q.measurePreserving
  have h := hmp.integral_comp Q.toHomeomorph.measurableEmbedding
    (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) * f (‖w‖⁻¹ • w))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [Function.comp_apply]
  rw [LinearIsometryEquiv.norm_map, map_smul]

/-!
### Part 3: Explicit 1D Integrals & Spherical Integrals for Elastic Green's Tensor
-/

private lemma integral_exp_I_Icc (z : ℝ) (hz : z ≠ 0) :
    (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, cexp (I * (z : ℂ) * (u : ℂ)) = ((Real.sin z / z : ℝ) : ℂ) := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hiz : I * (z : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hzC
  let F : ℝ → ℂ := fun u => cexp (I * (z : ℂ) * (u : ℂ)) / (I * (z : ℂ))
  have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (cexp (I * (z : ℂ) * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => I * (z : ℂ) * (t : ℂ)) (I * (z : ℂ) * 1) u :=
      Complex.ofRealCLM.hasDerivAt.const_mul (I * (z : ℂ))
    exact (h1.cexp.div_const (I * (z : ℂ))).congr_deriv (by field_simp [hiz, hzC])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]
  have h1 : cexp (I * (z : ℂ) * 1) = (Real.cos z : ℂ) + (Real.sin z : ℂ) * I := by
    rw [mul_one, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (I * (z : ℂ) * ((-1 : ℝ) : ℂ)) = (Real.cos z : ℂ) - (Real.sin z : ℂ) * I := by
    have : I * (z : ℂ) * ((-1 : ℝ) : ℂ) = ((-z : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]
  rw [Complex.ofReal_div]
  field_simp [hiz, hzC]
  ring

private lemma integral_sq_exp_I_Icc (z : ℝ) (hz : z ≠ 0) :
    (1 / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, ((u : ℂ) ^ 2) * cexp (I * (z : ℂ) * (u : ℂ)) =
      (((z ^ 2 * Real.sin z + 2 * z * Real.cos z - 2 * Real.sin z) / z ^ 3 : ℝ) : ℂ) := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hiz : I * (z : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hzC
  let c : ℂ := I * (z : ℂ)
  have hc : c ≠ 0 := hiz
  let F : ℝ → ℂ := fun u => cexp (c * (u : ℂ)) * ((u : ℂ) ^ 2 / c - 2 * (u : ℂ) / c ^ 2 + 2 / c ^ 3)
  have hF : ∀ u ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (((u : ℂ) ^ 2) * cexp (c * (u : ℂ))) u := by
    intro u _
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun t : ℝ => cexp (c * (t : ℂ))) (cexp (c * (u : ℂ)) * (c * 1)) u :=
      (hid.const_mul c).cexp
    have hpoly : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2 / c - 2 * (t : ℂ) / c ^ 2 + 2 / c ^ 3)
        (((2 : ℕ) * (u : ℂ) ^ (2 - 1) * 1) / c - (2 * 1) / c ^ 2 + 0) u :=
      (((hid.pow 2).div_const c).sub ((hid.const_mul 2).div_const (c ^ 2))).add (hasDerivAt_const u _)
    exact (hexp.mul hpoly).congr_deriv (by
      push_cast
      field_simp [hc]
      ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F, c]
  have h1 : cexp (I * (z : ℂ) * 1) = (Real.cos z : ℂ) + (Real.sin z : ℂ) * I := by
    rw [mul_one, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (I * (z : ℂ) * ((-1 : ℝ) : ℂ)) = (Real.cos z : ℂ) - (Real.sin z : ℂ) * I := by
    have : I * (z : ℂ) * ((-1 : ℝ) : ℂ) = ((-z : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
  field_simp [hiz, hzC]
  ring_nf
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hI3]
  ring

private noncomputable def flipCoord (k : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := fun w => (EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update w k (-w k))
        invFun := fun w => (EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update w k (-w k))
        map_add' := fun x y => by
          ext i
          by_cases hi : i = k
          · subst hi; simp [PiLp.add_apply]; ring
          · simp [Function.update_of_ne hi]
        map_smul' := fun c x => by
          ext i
          by_cases hi : i = k
          · subst hi; simp [PiLp.smul_apply]
          · simp [Function.update_of_ne hi]
        left_inv := fun x => by
          ext i
          by_cases hi : i = k
          · subst hi; simp
          · simp [hi]
        right_inv := fun x => by
          ext i
          by_cases hi : i = k
          · subst hi; simp
          · simp [hi] }
    norm_map' := fun w => by
      change ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update w k (-w k))‖ = ‖w‖
      have hsq : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update w k (-w k))‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [space_norm_sq_eq, space_norm_sq_eq]
        fin_cases k <;> simp [Function.update]
      nlinarith [norm_nonneg w, norm_nonneg ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update w k (-w k)))] }

private noncomputable def swap01 : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := fun w => mkSpace (w 1) (w 0) (w 2)
        invFun := fun w => mkSpace (w 1) (w 0) (w 2)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [mkSpace]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [mkSpace]
        left_inv := fun x => by ext i; fin_cases i <;> simp [mkSpace]
        right_inv := fun x => by ext i; fin_cases i <;> simp [mkSpace] }
    norm_map' := fun w => by
      change ‖mkSpace (w 1) (w 0) (w 2)‖ = ‖w‖
      have hsq : ‖mkSpace (w 1) (w 0) (w 2)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [space_norm_sq_eq, space_norm_sq_eq]; simp only [mkSpace_apply]; ring
      nlinarith [norm_nonneg w, norm_nonneg (mkSpace (w 1) (w 0) (w 2))] }

private lemma sphAvg_integrable_coord_exp_z (z : ℝ) (a b : Fin 3) :
    Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) *
      (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) * cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ)))) volume := by
  refine integrable_gauss_mul_bounded ?_ (by norm_num : (0 : ℝ) ≤ 1) ?_
  · have hca := (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)).comp_continuousOn continuousOn_unitVec
    have hcb := (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) b)).comp_continuousOn continuousOn_unitVec
    have hc2 := (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).comp_continuousOn continuousOn_unitVec
    have hcont := (hca.mul hcb).mul (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := I * (z : ℂ))).mul hc2))
    have hae : AEStronglyMeasurable _ (volume.restrict ({0}ᶜ : Set Space)) :=
      hcont.aestronglyMeasurable (isClosed_singleton.isOpen_compl).measurableSet
    have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
        have : {w : Space | w ∉ ({0}ᶜ : Set Space)} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space)))
    rwa [hrest] at hae
  · filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
      have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
      rw [this]; exact measure_singleton (0 : Space))] with w hw
    have hnorm1 : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have ha : ‖((‖w‖⁻¹ • w) a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le _ a).trans_eq hnorm1
    have hb : ‖((‖w‖⁻¹ • w) b : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le _ b).trans_eq hnorm1
    have hexp : ‖cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ))‖ = 1 := by
      have : I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ) = ((z * (‖w‖⁻¹ • w) 2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, mul_one]
    nlinarith [norm_nonneg ((‖w‖⁻¹ • w) a : ℂ), norm_nonneg ((‖w‖⁻¹ • w) b : ℂ)]

private lemma sphAvg_coord_mul_exp_z (z : ℝ) (a b : Fin 3) :
    sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) =
      if a = b then
        if a = 2 then (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, ((t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ))
        else (1 / 4 : ℂ) * ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ))
      else 0 := by
  have hswap01 : sphAvg (fun u => (u 0 : ℂ) * (u 0 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) =
      sphAvg (fun u => (u 1 : ℂ) * (u 1 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) := by
    have h := sphAvg_comp_isometry swap01 (fun u => (u 1 : ℂ) * (u 1 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ)))
    simpa [swap01, mkSpace] using h
  have h0_val : sphAvg (fun u => (u 0 : ℂ) * (u 0 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) =
      (1 / 4 : ℂ) * ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ)) := by
    have hadd : sphAvg (fun u => (u 0 : ℂ) * (u 0 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) +
        sphAvg (fun u => (u 1 : ℂ) * (u 1 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) =
        sphAvg (fun u => (1 - (u 2 : ℂ) ^ 2) * cexp (I * (z : ℂ) * (u 2 : ℂ))) := by
      unfold sphAvg
      rw [← mul_add, ← integral_add (sphAvg_integrable_coord_exp_z z 0 0) (sphAvg_integrable_coord_exp_z z 1 1)]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
        have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space))] with w hw
      have hu_sq : ((‖w‖⁻¹ • w) 0) ^ 2 + ((‖w‖⁻¹ • w) 1) ^ 2 + ((‖w‖⁻¹ • w) 2) ^ 2 = 1 := by
        rw [← space_norm_sq_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow]
      have hC : (((‖w‖⁻¹ • w) 0 : ℂ) * ((‖w‖⁻¹ • w) 0 : ℂ)) +
          (((‖w‖⁻¹ • w) 1 : ℂ) * ((‖w‖⁻¹ • w) 1 : ℂ)) =
          1 - ((‖w‖⁻¹ • w) 2 : ℂ) ^ 2 := by
        have := congr_arg (fun r : ℝ => (r : ℂ)) hu_sq
        push_cast at this
        linear_combination this
      linear_combination ((Real.exp (-‖w‖ ^ 2) : ℂ) * cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ))) * hC
    rw [← hswap01] at hadd
    rw [sphAvg_z_fun (fun t => (1 - (t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ))) (by fun_prop)] at hadd
    linear_combination (1 / 2 : ℂ) * hadd
  by_cases hab : a = b
  · subst hab
    fin_cases a
    · change sphAvg (fun u => (u 0 : ℂ) * (u 0 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) = _
      simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide]
      exact h0_val
    · change sphAvg (fun u => (u 1 : ℂ) * (u 1 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) = _
      simp only [↓reduceIte, show (1 : Fin 3) ≠ 2 by decide]
      rw [← hswap01]
      exact h0_val
    · change sphAvg (fun u => (u 2 : ℂ) * (u 2 : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) = _
      simp only [↓reduceIte]
      have h := sphAvg_z_fun (fun t => ((t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ))) (by fun_prop)
      simpa [sq] using h
  · simp only [hab, ↓reduceIte]
    have hex : ∃ k : Fin 3, k ≠ 2 ∧ (k = a ∨ k = b) := by
      fin_cases a <;> fin_cases b <;> simp_all
      · exact ⟨0, by decide, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr rfl⟩
      · exact ⟨1, by decide, Or.inl rfl⟩
      · exact ⟨0, by decide, Or.inr rfl⟩
      · exact ⟨1, by decide, Or.inr rfl⟩
    rcases hex with ⟨k, hk2, hkab⟩
    have hflip := sphAvg_comp_isometry (flipCoord k)
      (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ)))
    have hneg : sphAvg (fun u => ((flipCoord k u) a : ℂ) * ((flipCoord k u) b : ℂ) *
        cexp (I * (z : ℂ) * ((flipCoord k u) 2 : ℂ))) =
        -(sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ)))) := by
      unfold sphAvg
      rw [← mul_neg, ← integral_neg]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have h2 : (flipCoord k (‖w‖⁻¹ • w)) 2 = (‖w‖⁻¹ • w) 2 := by
        simp [flipCoord, Function.update_of_ne hk2.symm]
      rw [h2]
      rcases hkab with rfl | rfl
      · have ha : (flipCoord k (‖w‖⁻¹ • w)) k = -((‖w‖⁻¹ • w) k) := by simp [flipCoord]
        have hb : (flipCoord k (‖w‖⁻¹ • w)) b = (‖w‖⁻¹ • w) b := by
          simp [flipCoord, Function.update_of_ne (Ne.symm hab)]
        rw [ha, hb]; push_cast; ring
      · have ha : (flipCoord k (‖w‖⁻¹ • w)) a = (‖w‖⁻¹ • w) a := by
          simp [flipCoord, Function.update_of_ne hab]
        have hb : (flipCoord k (‖w‖⁻¹ • w)) k = -((‖w‖⁻¹ • w) k) := by simp [flipCoord]
        rw [ha, hb]; push_cast; ring
    rw [hneg] at hflip
    have : (2 : ℂ) * sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) = 0 := by
      linear_combination -hflip
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

private lemma sphAvg_integrable_coord_exp (k : ℝ) (x : Space) (a b : Fin 3) :
    Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) *
      (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) * cexp (I * (k : ℂ) * (⟪‖w‖⁻¹ • w, x⟫ : ℂ)))) volume := by
  refine integrable_gauss_mul_bounded ?_ (by norm_num : (0 : ℝ) ≤ 1) ?_
  · have hca := (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)).comp_continuousOn continuousOn_unitVec
    have hcb := (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) b)).comp_continuousOn continuousOn_unitVec
    have hcx : ContinuousOn (fun w : Space => (⟪‖w‖⁻¹ • w, x⟫ : ℂ)) ({0}ᶜ) :=
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).comp_continuousOn continuousOn_unitVec
    have hcont := (hca.mul hcb).mul (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := I * (k : ℂ))).mul hcx))
    have hae : AEStronglyMeasurable _ (volume.restrict ({0}ᶜ : Set Space)) :=
      hcont.aestronglyMeasurable (isClosed_singleton.isOpen_compl).measurableSet
    have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
        have : {w : Space | w ∉ ({0}ᶜ : Set Space)} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space)))
    rwa [hrest] at hae
  · filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
      have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
      rw [this]; exact measure_singleton (0 : Space))] with w hw
    have hnorm1 : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have ha : ‖((‖w‖⁻¹ • w) a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le _ a).trans_eq hnorm1
    have hb : ‖((‖w‖⁻¹ • w) b : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]; exact (PiLp.norm_apply_le _ b).trans_eq hnorm1
    have hexp : ‖cexp (I * (k : ℂ) * (⟪‖w‖⁻¹ • w, x⟫ : ℂ))‖ = 1 := by
      have : I * (k : ℂ) * (⟪‖w‖⁻¹ • w, x⟫ : ℂ) = ((k * ⟪‖w‖⁻¹ • w, x⟫ : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hexp, mul_one]
    nlinarith [norm_nonneg ((‖w‖⁻¹ • w) a : ℂ), norm_nonneg ((‖w‖⁻¹ • w) b : ℂ)]

private lemma sphAvg_integrable_exp (k : ℝ) (x : Space) :
    Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) *
      cexp (I * (k : ℂ) * (⟪‖w‖⁻¹ • w, x⟫ : ℂ))) volume := by
  refine integrable_gauss_mul_bounded ?_ (by norm_num : (0 : ℝ) ≤ 1) ?_
  · have hcx : ContinuousOn (fun w : Space => (⟪‖w‖⁻¹ • w, x⟫ : ℂ)) ({0}ᶜ) :=
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).comp_continuousOn continuousOn_unitVec
    have hcont := Complex.continuous_exp.comp_continuousOn ((continuousOn_const (c := I * (k : ℂ))).mul hcx)
    have hae : AEStronglyMeasurable _ (volume.restrict ({0}ᶜ : Set Space)) :=
      hcont.aestronglyMeasurable (isClosed_singleton.isOpen_compl).measurableSet
    have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
        have : {w : Space | w ∉ ({0}ᶜ : Set Space)} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space)))
    rwa [hrest] at hae
  · filter_upwards with w
    have : I * (k : ℂ) * (⟪‖w‖⁻¹ • w, x⟫ : ℂ) = ((k * ⟪‖w‖⁻¹ • w, x⟫ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma sphAvg_compressive_im (c om : ℝ) (hc : 0 < c) (hom : 0 < om) (x : Space) (a b : Fin 3) :
    (3 : ℂ) * sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) =
      if x = 0 then (if a = b then 1 else 0)
      else ((compressivePart c om x a b).im : ℂ) := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have h0 := sphAvg_coord_mul_exp_z 0 a b
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    rw [h0]
    split_ifs with hab ha2
    · have h1 : ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 = (2 / 3 : ℂ) := by
        have hC : ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 = ((∫ t in (-1 : ℝ)..1, t ^ 2 : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_ofReal]; congr 1; ext t; push_cast; rfl
        rw [hC, integral_pow]; push_cast; ring
      rw [h1]; ring
    · have h1 : ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) = (4 / 3 : ℂ) := by
        have hsq : ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 = (2 / 3 : ℂ) := by
          have hC : ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 = ((∫ t in (-1 : ℝ)..1, t ^ 2 : ℝ) : ℂ) := by
            rw [← intervalIntegral.integral_ofReal]; congr 1; ext t; push_cast; rfl
          rw [hC, integral_pow]; push_cast; ring
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const, hsq, Complex.real_smul]
        push_cast; ring
      rw [h1]; ring
    · ring
  · simp only [hx, ↓reduceIte]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hk : 0 < om / c := div_pos hom hc
    set z : ℝ := om / c * ‖x‖
    have hz : 0 < z := mul_pos hk hxpos
    set e : Space := ‖x‖⁻¹ • x
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨u0, v0, hu0, hv0, hu0e, hv0e, hu0v0⟩ := exists_orthonormal_frame e he
    let Q := frameIsometry u0 v0 e hu0 hv0 he hu0e hv0e hu0v0
    have hQx : ∀ w : Space, ⟪Q w, x⟫ = ‖x‖ * w 2 := by
      intro w
      have hx_eq : x = ‖x‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hxpos.ne']
      conv_lhs => rw [hx_eq]
      rw [inner_smul_right]
      change ‖x‖ * ⟪w 0 • u0 + w 1 • v0 + w 2 • e, e⟫ = ‖x‖ * w 2
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hu0e, hv0e,
        real_inner_self_eq_norm_sq, he]
      ring
    have hQa : ∀ (w : Space) (i : Fin 3), (Q w) i = w 0 * u0 i + w 1 * v0 i + w 2 * e i := by
      intro w i
      change (w 0 • u0 + w 1 • v0 + w 2 • e) i = _
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← sphAvg_comp_isometry Q]
    let q : Fin 3 → Fin 3 → ℝ := fun i j => match j with | 0 => u0 i | 1 => v0 i | 2 => e i
    have hQa_sum : ∀ (w : Space) (i : Fin 3), ((Q w) i : ℂ) = ∑ j : Fin 3, (q i j : ℂ) * (w j : ℂ) := by
      intro w i
      rw [Fin.sum_univ_three, hQa w i]
      dsimp [q]; push_cast; ring
    have hexpand : sphAvg (fun u => ((Q u) a : ℂ) * ((Q u) b : ℂ) *
        cexp (I * ((om / c : ℝ) : ℂ) * (⟪Q u, x⟫ : ℂ))) =
        ∑ j : Fin 3, ∑ l : Fin 3, ((q a j * q b l : ℝ) : ℂ) *
          sphAvg (fun u => (u j : ℂ) * (u l : ℂ) * cexp (I * (z : ℂ) * (u 2 : ℂ))) := by
      unfold sphAvg
      have hint_jl : ∀ j l : Fin 3, Integrable (fun w : Space =>
          ((q a j * q b l : ℝ) : ℂ) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
            (((‖w‖⁻¹ • w) j : ℂ) * ((‖w‖⁻¹ • w) l : ℂ) * cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ))))) volume :=
        fun j l => (sphAvg_integrable_coord_exp_z z j l).const_mul ((q a j * q b l : ℝ) : ℂ)
      have hsum_int : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
          (((Q (‖w‖⁻¹ • w)) a : ℂ) * ((Q (‖w‖⁻¹ • w)) b : ℂ) *
            cexp (I * ((om / c : ℝ) : ℂ) * (⟪Q (‖w‖⁻¹ • w), x⟫ : ℂ))) =
          ∑ j : Fin 3, ∑ l : Fin 3, ((q a j * q b l : ℝ) : ℂ) *
            ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
              (((‖w‖⁻¹ • w) j : ℂ) * ((‖w‖⁻¹ • w) l : ℂ) * cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ))) := by
        have hcongr : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
            (((Q (‖w‖⁻¹ • w)) a : ℂ) * ((Q (‖w‖⁻¹ • w)) b : ℂ) *
              cexp (I * ((om / c : ℝ) : ℂ) * (⟪Q (‖w‖⁻¹ • w), x⟫ : ℂ))) =
            ∫ w : Space, ∑ j : Fin 3, ∑ l : Fin 3, ((q a j * q b l : ℝ) : ℂ) *
              ((Real.exp (-‖w‖ ^ 2) : ℂ) *
                (((‖w‖⁻¹ • w) j : ℂ) * ((‖w‖⁻¹ • w) l : ℂ) * cexp (I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ)))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          dsimp only
          rw [hQx, hQa_sum _ a, hQa_sum _ b]
          have hz_arg : I * ((om / c : ℝ) : ℂ) * ((‖x‖ * (‖w‖⁻¹ • w) 2 : ℝ) : ℂ) =
              I * (z : ℂ) * ((‖w‖⁻¹ • w) 2 : ℂ) := by
            simp only [z]; push_cast; ring
          rw [hz_arg]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          push_cast; ring
        rw [hcongr, integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun l _ => hint_jl j l))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ (fun l _ => hint_jl j l)]
        refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      rw [hsum_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hexpand]
    have hQorth' : q a 0 * q b 0 + q a 1 * q b 1 + q a 2 * q b 2 = if a = b then 1 else 0 := by
      have hinner : ∀ x y : Space, ⟪x, u0⟫ * ⟪y, u0⟫ + ⟪x, v0⟫ * ⟪y, v0⟫ + ⟪x, e⟫ * ⟪y, e⟫ = ⟪x, y⟫ := by
        intro x y
        have h := Q.symm.inner_map_map x y
        have hsymm : ∀ w : Space, Q.symm w = mkSpace ⟪w, u0⟫ ⟪w, v0⟫ ⟪w, e⟫ := fun _ => rfl
        rw [hsymm, hsymm, space_inner_eq] at h
        simpa only [mkSpace_apply] using h
      have hspec := hinner (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      have hsingle : ∀ (i : Fin 3) (w : Space), ⟪EuclideanSpace.single i (1 : ℝ), w⟫ = w i := by
        intro i w; rw [EuclideanSpace.inner_single_left]; simp
      simp only [hsingle, EuclideanSpace.single_apply] at hspec
      simpa [q, eq_comm] using hspec
    simp_rw [sphAvg_coord_mul_exp_z]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, mul_zero, add_zero, zero_add]
    have hI0 := integral_exp_I_Icc z hz.ne'
    have hI2 := integral_sq_exp_I_Icc z hz.ne'
    have hIperp : (1 / 4 : ℂ) * ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ)) =
        (((Real.sin z - z * Real.cos z) / z ^ 3 : ℝ) : ℂ) := by
      have hsub : ∫ t in (-1 : ℝ)..1, (1 - (t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ)) =
          (∫ t in (-1 : ℝ)..1, cexp (I * (z : ℂ) * (t : ℂ))) -
          (∫ t in (-1 : ℝ)..1, ((t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ))) := by
        rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hsub, mul_sub]
      have h1 : (1 / 4 : ℂ) * ∫ t in (-1 : ℝ)..1, cexp (I * (z : ℂ) * (t : ℂ)) =
          (1 / 2 : ℂ) * ((Real.sin z / z : ℝ) : ℂ) := by linear_combination (1 / 2 : ℂ) * hI0
      have h2 : (1 / 4 : ℂ) * ∫ t in (-1 : ℝ)..1, ((t : ℂ) ^ 2) * cexp (I * (z : ℂ) * (t : ℂ)) =
          (1 / 2 : ℂ) * (((z ^ 2 * Real.sin z + 2 * z * Real.cos z - 2 * Real.sin z) / z ^ 3 : ℝ) : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hI2
      rw [h1, h2]
      have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      field_simp [hzC]
      ring
    rw [hIperp, hI2]
    have hq_perp : q a 0 * q b 0 + q a 1 * q b 1 = (if a = b then (1 : ℝ) else 0) - e a * e b := by
      dsimp [q] at hQorth'; linarith
    have hcomp_im : (compressivePart c om x a b).im =
        Real.sin z / z * (if a = b then (1 : ℝ) else 0) -
        ((z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3) *
          ((if a = b then (1 : ℝ) else 0) - 3 * (e a * e b)) := by
      have hknorm : ‖(om / c) • x‖ = z := by rw [norm_smul, Real.norm_of_nonneg hk.le]
      have houter : (1 - ((3 : ℂ) / (‖(om / c) • x‖ : ℂ) ^ 2) • outerC ((om / c) • x)) a b =
          ((((if a = b then (1 : ℝ) else 0) - 3 * (e a * e b)) : ℝ) : ℂ) := by
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, outerC,
          Matrix.vecMulVec_apply, PiLp.smul_apply, hknorm, z, e]
        have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
        have homC : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hom.ne'
        have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
        split_ifs <;> push_cast <;> field_simp [hcC, homC, hxC]
      have hval : compressivePart c om x a b =
          (cexp (I * (z : ℂ)) / (z : ℂ)) * (if a = b then (1 : ℂ) else 0) -
          (cexp (I * (z : ℂ)) / (z : ℂ) * (1 + 3 * I / (z : ℂ) - 3 / (z : ℂ) ^ 2)) *
            ((((if a = b then (1 : ℝ) else 0) - 3 * (e a * e b)) : ℝ) : ℂ) := by
        unfold compressivePart auxF
        change (cexp (I * (z : ℂ)) / (z : ℂ)) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) a b -
            (1 + 3 * I / (‖(om / c) • x‖ : ℂ) - 3 / (‖(om / c) • x‖ : ℂ) ^ 2) *
              ((1 : Matrix (Fin 3) (Fin 3) ℂ) - ((3 : ℂ) / (‖(om / c) • x‖ : ℂ) ^ 2) • outerC ((om / c) • x)) a b) = _
        rw [houter, hknorm, Matrix.one_apply]
        ring
      rw [hval, Complex.sub_im]
      congr 1
      · split_ifs
        · rw [mul_one, mul_one, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ ((z⁻¹ : ℝ) : ℂ),
            Complex.im_ofReal_mul, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin]
          simp [div_eq_inv_mul, Complex.sin_ofReal_re]
        · simp
      · rw [Complex.im_mul_ofReal]
        congr 1
        have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
        have hsc : cexp (I * (z : ℂ)) / (z : ℂ) * (1 + 3 * I / (z : ℂ) - 3 / (z : ℂ) ^ 2) =
            cexp (I * (z : ℂ)) * (((z ^ 2 - 3 : ℝ) : ℂ) + ((3 * z : ℝ) : ℂ) * I) / ((z ^ 3 : ℝ) : ℂ) := by
          push_cast; field_simp [hzC]; ring
        rw [hsc, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ (((z ^ 3)⁻¹ : ℝ) : ℂ),
          Complex.im_ofReal_mul, mul_comm I (z : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
        field_simp [hz.ne']; ring
    rw [hcomp_im]
    have hreal_id : 3 * ((q a 0 * q b 0) * ((Real.sin z - z * Real.cos z) / z ^ 3) +
        (q a 1 * q b 1) * ((Real.sin z - z * Real.cos z) / z ^ 3) +
        (q a 2 * q b 2) * ((z ^ 2 * Real.sin z + 2 * z * Real.cos z - 2 * Real.sin z) / z ^ 3)) =
        Real.sin z / z * (if a = b then (1 : ℝ) else 0) -
        ((z ^ 2 * Real.sin z - 3 * Real.sin z + 3 * z * Real.cos z) / z ^ 3) *
          ((if a = b then (1 : ℝ) else 0) - 3 * (e a * e b)) := by
      have h1 : (q a 0 * q b 0) * ((Real.sin z - z * Real.cos z) / z ^ 3) +
          (q a 1 * q b 1) * ((Real.sin z - z * Real.cos z) / z ^ 3) =
          ((if a = b then (1 : ℝ) else 0) - e a * e b) * ((Real.sin z - z * Real.cos z) / z ^ 3) := by
        rw [← add_mul, hq_perp]
      rw [h1]
      have hq2 : q a 2 * q b 2 = e a * e b := rfl
      rw [hq2]
      field_simp [hz.ne']
      ring
    have hC := congr_arg (fun r : ℝ => (r : ℂ)) hreal_id
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] using hC

private lemma sphAvg_shear_im (c om : ℝ) (hc : 0 < c) (hom : 0 < om) (x : Space) (a b : Fin 3) :
    (3 / 2 : ℂ) * sphAvg (fun u => ((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
        cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) =
      if x = 0 then (if a = b then 1 else 0)
      else ((shearPart c om x a b).im : ℂ) := by
  have hcomp := sphAvg_compressive_im c om hc hom x a b
  have hscalar : sphAvg (fun u => cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) =
      if x = 0 then 1 else ((Real.sin (om / c * ‖x‖) / (om / c * ‖x‖) : ℝ) : ℂ) := by
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h := sphAvg_z_fun (fun _ => (1 : ℂ)) continuous_const
      simp only [intervalIntegral.integral_const, Complex.real_smul, mul_one] at h
      rw [h]; push_cast; ring
    · simp only [hx, ↓reduceIte]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hk : 0 < om / c := div_pos hom hc
      have hz : 0 < om / c * ‖x‖ := mul_pos hk hxpos
      set e : Space := ‖x‖⁻¹ • x
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
      obtain ⟨u0, v0, hu0, hv0, hu0e, hv0e, hu0v0⟩ := exists_orthonormal_frame e he
      let Q := frameIsometry u0 v0 e hu0 hv0 he hu0e hv0e hu0v0
      rw [← sphAvg_comp_isometry Q]
      have hQx : ∀ w : Space, ⟪Q w, x⟫ = ‖x‖ * w 2 := by
        intro w
        have hx_eq : x = ‖x‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hxpos.ne']
        conv_lhs => rw [hx_eq]
        rw [inner_smul_right]
        change ‖x‖ * ⟪w 0 • u0 + w 1 • v0 + w 2 • e, e⟫ = ‖x‖ * w 2
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hu0e, hv0e,
          real_inner_self_eq_norm_sq, he]
        ring
      have hcongr : sphAvg (fun u => cexp (I * ((om / c : ℝ) : ℂ) * (⟪Q u, x⟫ : ℂ))) =
          sphAvg (fun u => cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ) * (u 2 : ℂ))) := by
        unfold sphAvg; congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        dsimp only
        rw [hQx]; congr 2; push_cast; ring
      rw [hcongr, sphAvg_z_fun (fun t => cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ) * (t : ℂ))) (by fun_prop),
        integral_exp_I_Icc _ hz.ne']
  have hlin : sphAvg (fun u => ((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
        cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) =
      (if a = b then (1 : ℂ) else 0) * sphAvg (fun u => cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) -
      sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) := by
    unfold sphAvg
    rw [mul_left_comm (if a = b then (1 : ℂ) else 0), ← mul_sub]
    congr 1
    rw [← integral_const_mul, ← integral_sub
      ((sphAvg_integrable_exp (om / c) x).const_mul _) (sphAvg_integrable_coord_exp (om / c) x a b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only; ring
  rw [hlin, mul_sub]
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte] at hcomp hscalar ⊢
    rw [hscalar]
    have hcomp' : sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, 0⟫ : ℂ))) =
        (1 / 3 : ℂ) * (if a = b then (1 : ℂ) else 0) := by linear_combination (1 / 3 : ℂ) * hcomp
    rw [hcomp']; ring
  · simp only [hx, ↓reduceIte] at hcomp hscalar ⊢
    rw [hscalar]
    have hcomp' : sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * ((om / c : ℝ) : ℂ) * (⟪u, x⟫ : ℂ))) =
        (1 / 3 : ℂ) * ((compressivePart c om x a b).im : ℂ) := by linear_combination (1 / 3 : ℂ) * hcomp
    rw [hcomp']
    have hrel : (shearPart c om x a b).im + (1 / 2 : ℝ) * (compressivePart c om x a b).im =
        (3 / 2 : ℝ) * (Real.sin (om / c * ‖x‖) / (om / c * ‖x‖)) * (if a = b then (1 : ℝ) else 0) := by
      have hmat : shearPart c om x a b + (1 / 2 : ℂ) * compressivePart c om x a b =
          (3 / 2 : ℂ) * (cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ)) / ((om / c * ‖x‖ : ℝ) : ℂ)) *
            (if a = b then (1 : ℂ) else 0) := by
        unfold shearPart compressivePart
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
        ring
      have him := congr_arg Complex.im hmat
      rw [Complex.add_im, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul] at him
      rw [him]
      have hsc : (cexp (I * ((om / c * ‖x‖ : ℝ) : ℂ)) / ((om / c * ‖x‖ : ℝ) : ℂ)).im =
          Real.sin (om / c * ‖x‖) / (om / c * ‖x‖) := by
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm _ (((om / c * ‖x‖)⁻¹ : ℝ) : ℂ),
          Complex.im_ofReal_mul, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        ring
      split_ifs
      · rw [mul_one, mul_one, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, hsc]
      · simp
    split_ifs at hrel ⊢
    · have hrelC := congr_arg (fun r : ℝ => (r : ℂ)) hrel
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one] at hrelC
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
      linear_combination -hrelC
    · have hrelC := congr_arg (fun r : ℝ => (r : ℂ)) hrel
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_one, Complex.ofReal_zero] at hrelC
      linear_combination -hrelC

/-!
### Part 4: Separating Direction & 1D Identity Theorem Exponential Peeling
-/

private lemma exists_separating_unit_vec {N : ℕ} (r : Fin N → Space) (hr : Function.Injective r) :
    ∃ v : Space, ‖v‖ = 1 ∧ Function.Injective (fun m : Fin N => ⟪v, r m⟫) := by
  let badSet : Set ℝ := ⋃ (m : Fin N), ⋃ (n : Fin N), ⋃ (_ : m ≠ n),
    {t : ℝ | ⟪mkSpace 1 t (t ^ 2), r m - r n⟫ = 0}
  have hfin : badSet.Finite := by
    refine Set.finite_iUnion fun m => Set.finite_iUnion fun n => Set.finite_iUnion fun hmn => ?_
    set d : Space := r m - r n
    have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hmn (hr h))
    let P : Polynomial ℝ := Polynomial.C (d 0) + Polynomial.C (d 1) * Polynomial.X +
      Polynomial.C (d 2) * Polynomial.X ^ 2
    have hPne : P ≠ 0 := by
      intro h0
      have hc0 : P.coeff 0 = 0 := by rw [h0]; simp
      have hc1 : P.coeff 1 = 0 := by rw [h0]; simp
      have hc2 : P.coeff 2 = 0 := by rw [h0]; simp
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      apply hd
      ext i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hsub : {t : ℝ | ⟪mkSpace 1 t (t ^ 2), d⟫ = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
        Polynomial.IsRoot.def, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      rw [Set.mem_setOf_eq, space_inner_eq] at ht
      simp only [mkSpace_apply] at ht
      linarith
    exact (P.roots.toFinset.finite_toSet).subset hsub
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ badSet := (Set.infinite_univ.diff hfin).nonempty |> fun ⟨t, _, ht⟩ => ⟨t, ht⟩
  set v0 : Space := mkSpace 1 t (t ^ 2)
  have hv0_pos : 0 < ‖v0‖ := by
    have hsq : 1 ≤ ‖v0‖ ^ 2 := by
      rw [space_norm_sq_eq]; simp only [v0, mkSpace_apply]; nlinarith
    nlinarith [norm_nonneg v0]
  refine ⟨‖v0‖⁻¹ • v0, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0_pos.le), inv_mul_cancel₀ hv0_pos.ne']
  · intro m n hmn
    by_contra hne
    apply ht
    simp only [badSet, Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨m, n, hne, ?_⟩
    rw [inner_sub_right]
    have h1 : ‖v0‖⁻¹ * ⟪v0, r m⟫ = ‖v0‖⁻¹ * ⟪v0, r n⟫ := by
      simpa [inner_smul_left, RCLike.conj_to_real] using hmn
    have h2 : ⟪v0, r m⟫ = ⟪v0, r n⟫ := mul_left_cancel₀ (inv_ne_zero hv0_pos.ne') h1
    linarith

private lemma exponential_sum_peeling_pair {N : ℕ} {k : ℝ} (hk : 0 < k)
    (a b : Fin N → ℝ) (hb : Function.Injective b) (α β : Fin N → ℂ)
    (hplus : ∀ z : ℂ, ∑ m : Fin N, (α m * Complex.cos z + β m * Complex.sin z) *
      cexp (-I * (k : ℂ) * ((a m : ℂ) * Complex.cos z + (b m : ℂ) * Complex.sin z)) = 0)
    (hminus : ∀ z : ℂ, ∑ m : Fin N, (-α m * Complex.cos z + β m * Complex.sin z) *
      cexp (-I * (k : ℂ) * (-(a m : ℂ) * Complex.cos z + (b m : ℂ) * Complex.sin z)) = 0) :
    ∀ m : Fin N, α m = 0 ∧ β m = 0 := by
  have hmax_limit : ∀ (a' : Fin N → ℝ) (α' : Fin N → ℂ),
      (∀ z : ℂ, ∑ m : Fin N, (α' m * Complex.cos z + β m * Complex.sin z) *
        cexp (-I * (k : ℂ) * ((a' m : ℂ) * Complex.cos z + (b m : ℂ) * Complex.sin z)) = 0) →
      ∀ mstar : Fin N, (∀ m : Fin N, m ≠ mstar → (α' m ≠ 0 ∨ β m ≠ 0) → b m < b mstar) →
      α' mstar + I * β mstar = 0 := by
    intro a' α' hv mstar hmstar
    have hlim : Tendsto (fun y : ℝ =>
        (∑ m : Fin N, (α' m * Complex.cos (I * (y : ℂ)) + β m * Complex.sin (I * (y : ℂ))) *
          cexp (-I * (k : ℂ) * ((a' m : ℂ) * Complex.cos (I * (y : ℂ)) + (b m : ℂ) * Complex.sin (I * (y : ℂ))))) /
        (((Real.cosh y : ℝ) : ℂ) *
          cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * Complex.cos (I * (y : ℂ)) +
            (b mstar : ℂ) * Complex.sin (I * (y : ℂ))))))
        atTop (𝓝 (α' mstar + I * β mstar)) := by
      have hterm : ∀ m : Fin N, Tendsto (fun y : ℝ =>
          ((α' m * Complex.cos (I * (y : ℂ)) + β m * Complex.sin (I * (y : ℂ))) *
            cexp (-I * (k : ℂ) * ((a' m : ℂ) * Complex.cos (I * (y : ℂ)) + (b m : ℂ) * Complex.sin (I * (y : ℂ))))) /
          (((Real.cosh y : ℝ) : ℂ) *
            cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * Complex.cos (I * (y : ℂ)) +
              (b mstar : ℂ) * Complex.sin (I * (y : ℂ))))))
          atTop (𝓝 (if m = mstar then α' mstar + I * β mstar else 0)) := by
        intro m
        have hcosI : ∀ y : ℝ, Complex.cos (I * (y : ℂ)) = (Real.cosh y : ℂ) := by
          intro y; rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
        have hsinI : ∀ y : ℝ, Complex.sin (I * (y : ℂ)) = I * (Real.sinh y : ℂ) := by
          intro y; rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh]; ring
        have htanh : Tendsto (fun y : ℝ => Real.sinh y / Real.cosh y) atTop (𝓝 1) := by
          have h1 : Tendsto (fun y : ℝ => (1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y))) atTop (𝓝 1) := by
            have he : Tendsto (fun y : ℝ => Real.exp (-2 * y)) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
            have hnum : Tendsto (fun y : ℝ => 1 - Real.exp (-2 * y)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub he
            have hden : Tendsto (fun y : ℝ => 1 + Real.exp (-2 * y)) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add he
            have hdiv := hnum.div hden (by norm_num)
            rw [sub_zero, add_zero, div_one] at hdiv
            exact hdiv.congr fun _ => rfl
          refine h1.congr fun y => ?_
          rw [Real.sinh_eq, Real.cosh_eq]
          have hpos : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
          have h2 : Real.exp (-2 * y) = Real.exp (-y) / Real.exp y := by
            rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          rw [h2, Real.exp_neg]
          have hpos2 : 0 < Real.exp y + (Real.exp y)⁻¹ := by positivity
          field_simp [hpos, hpos2.ne']
        by_cases hmm : m = mstar
        · subst hmm
          simp only [↓reduceIte]
          have hlim' : Tendsto (fun y : ℝ => α' m + I * β m * ((Real.sinh y / Real.cosh y : ℝ) : ℂ))
              atTop (𝓝 (α' m + I * β m)) := by
            have := ((Complex.continuous_ofReal.continuousAt.tendsto.comp htanh).const_mul (I * β m)).const_add (α' m)
            simpa using this
          refine hlim'.congr fun y => ?_
          rw [hcosI y, hsinI y, Complex.ofReal_div]
          have hch : (Real.cosh y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos y).ne'
          have hexp : cexp (-I * (k : ℂ) * ((a' m : ℂ) * (Real.cosh y : ℂ) + (b m : ℂ) * (I * (Real.sinh y : ℂ)))) ≠ 0 :=
            Complex.exp_ne_zero _
          field_simp [hch, hexp]
        · simp only [hmm, ↓reduceIte]
          by_cases hzero : α' m = 0 ∧ β m = 0
          · rcases hzero with ⟨hα0, hβ0⟩
            simp [hα0, hβ0]
          · have hlt : b m < b mstar := hmstar m hmm (by tauto)
            have hdiff : 0 < k * (b mstar - b m) := mul_pos hk (sub_pos.mpr hlt)
            have hdom : Tendsto (fun y : ℝ => (‖α' m‖ + ‖β m‖) * Real.exp (-(k * (b mstar - b m)) * Real.sinh y))
                atTop (𝓝 0) := by
              have hsinh : Tendsto Real.sinh atTop atTop := by
                have h1 : Tendsto (fun y : ℝ => Real.exp y / 2 - 1 / 2) atTop atTop :=
                  (Real.tendsto_exp_atTop.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds
                refine tendsto_atTop_mono' atTop ?_ h1
                filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
                rw [Real.sinh_eq]
                have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                linarith
              have hexp := Real.tendsto_exp_atBot.comp
                (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hdiff) hsinh)
              simpa using hexp.const_mul (‖α' m‖ + ‖β m‖)
            refine squeeze_zero_norm' ?_ hdom
            filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
            rw [hcosI y, hsinI y]
            have hch_pos : 0 < Real.cosh y := Real.cosh_pos y
            have hsinh_le : |Real.sinh y| ≤ Real.cosh y := by
              rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hy), Real.sinh_eq, Real.cosh_eq]
              linarith [Real.exp_pos (-y)]
            have h1 : ‖α' m * (Real.cosh y : ℂ) + β m * (I * (Real.sinh y : ℂ))‖ / Real.cosh y ≤ ‖α' m‖ + ‖β m‖ := by
              rw [div_le_iff₀ hch_pos]
              calc ‖α' m * (Real.cosh y : ℂ) + β m * (I * (Real.sinh y : ℂ))‖
                  ≤ ‖α' m * (Real.cosh y : ℂ)‖ + ‖β m * (I * (Real.sinh y : ℂ))‖ := norm_add_le _ _
                _ = ‖α' m‖ * Real.cosh y + ‖β m‖ * |Real.sinh y| := by
                    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                      Complex.norm_real, Real.norm_of_nonneg hch_pos.le, Real.norm_eq_abs]
                _ ≤ ‖α' m‖ * Real.cosh y + ‖β m‖ * Real.cosh y := by gcongr
                _ = (‖α' m‖ + ‖β m‖) * Real.cosh y := by ring
            have hnorm_exp : ‖cexp (-I * (k : ℂ) * ((a' m : ℂ) * (Real.cosh y : ℂ) + (b m : ℂ) * (I * (Real.sinh y : ℂ)))) /
                cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * (Real.cosh y : ℂ) + (b mstar : ℂ) * (I * (Real.sinh y : ℂ))))‖ =
                Real.exp (-(k * (b mstar - b m)) * Real.sinh y) := by
              rw [← Complex.exp_sub, Complex.norm_exp]
              congr 1
              simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
                Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
              ring
            have hrearr :
                ((α' m * (Real.cosh y : ℂ) + β m * (I * (Real.sinh y : ℂ))) *
                  cexp (-I * (k : ℂ) * ((a' m : ℂ) * (Real.cosh y : ℂ) + (b m : ℂ) * (I * (Real.sinh y : ℂ))))) /
                ((Real.cosh y : ℂ) *
                  cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * (Real.cosh y : ℂ) + (b mstar : ℂ) * (I * (Real.sinh y : ℂ))))) =
                ((α' m * (Real.cosh y : ℂ) + β m * (I * (Real.sinh y : ℂ))) / (Real.cosh y : ℂ)) *
                (cexp (-I * (k : ℂ) * ((a' m : ℂ) * (Real.cosh y : ℂ) + (b m : ℂ) * (I * (Real.sinh y : ℂ)))) /
                  cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * (Real.cosh y : ℂ) + (b mstar : ℂ) * (I * (Real.sinh y : ℂ))))) := by
              ring
            rw [hrearr, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hch_pos.le, hnorm_exp]
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hsum := tendsto_finset_sum Finset.univ (fun m _ => hterm m)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      refine hsum.congr fun y => ?_
      rw [Finset.sum_div]
    have hzero : Tendsto (fun y : ℝ =>
        (∑ m : Fin N, (α' m * Complex.cos (I * (y : ℂ)) + β m * Complex.sin (I * (y : ℂ))) *
          cexp (-I * (k : ℂ) * ((a' m : ℂ) * Complex.cos (I * (y : ℂ)) + (b m : ℂ) * Complex.sin (I * (y : ℂ))))) /
        (((Real.cosh y : ℝ) : ℂ) *
          cexp (-I * (k : ℂ) * ((a' mstar : ℂ) * Complex.cos (I * (y : ℂ)) +
            (b mstar : ℂ) * Complex.sin (I * (y : ℂ)))))) atTop (𝓝 0) := by
      simpa only [hv, zero_div] using tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  by_contra hall
  have hex : ∃ m : Fin N, α m ≠ 0 ∨ β m ≠ 0 := by
    by_contra h
    apply hall
    intro m
    by_contra hnm
    apply h
    exact ⟨m, by tauto⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun m => α m ≠ 0 ∨ β m ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := hex
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  obtain ⟨mstar, hmstar_mem, hmstar_max⟩ := S.exists_max_image b hSne
  have hmstar_gt : ∀ m : Fin N, m ≠ mstar → (α m ≠ 0 ∨ β m ≠ 0) → b m < b mstar := by
    intro m hne hnz
    have hle := hmstar_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hnz⟩)
    exact lt_of_le_of_ne hle (fun heq => hne (hb heq))
  have hmstar_gt' : ∀ m : Fin N, m ≠ mstar → (-α m ≠ 0 ∨ β m ≠ 0) → b m < b mstar := by
    intro m hne hnz
    exact hmstar_gt m hne (by simpa using hnz)
  have h1 := hmax_limit a α hplus mstar hmstar_gt
  have h2 := hmax_limit (fun m => -a m) (fun m => -α m) (by
    intro z; simpa using hminus z) mstar hmstar_gt'
  have hα0 : α mstar = 0 := by
    have : (2 : ℂ) * α mstar = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hβ0 : β mstar = 0 := by
    have : I * β mstar = 0 := by linear_combination h1 - hα0
    exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
  have hmstar_nz := (Finset.mem_filter.mp hmstar_mem).2
  rcases hmstar_nz with h | h
  · exact h hα0
  · exact h hβ0

private lemma analytic_zero_of_real_zero (F : ℂ → ℂ) (hdiff : Differentiable ℂ F)
    (hreal : ∀ θ : ℝ, F (θ : ℂ) = 0) : ∀ z : ℂ, F z = 0 := by
  have han : AnalyticOnNhd ℂ F Set.univ :=
    fun z _ => hdiff.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVopen, h0V, hsub⟩
    rw [Metric.isOpen_iff] at hVopen
    obtain ⟨ε, hε, hball⟩ := hVopen 0 h0V
    refine ⟨((ε / 2 : ℝ) : ℂ), hsub ⟨hball ?_, ?_⟩, hreal (ε / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-!
### Part 5: Main Proof of `greenMatrix_eigenvalue_im_pos`
-/

private lemma greenMatrix_quad_form_eq_sphAvg {N : ℕ} (rho0 cp cs om0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom0 : 0 < om0)
    (r : Fin N → Space) (hr : Function.Injective r)
    (lam : ℂ) (v : Idx N → ℂ)
    (heig : (greenMatrix rho0 cp cs om0 r).mulVec v = lam • v) :
    lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 =
      gaussZ⁻¹ * ∫ w : Space, Real.exp (-‖w‖ ^ 2) *
        (3 * (1 / (1 + 2 * (cp / cs) ^ 3)) *
            ‖∑ m : Fin N, (∑ a : Fin 3, (((‖w‖⁻¹ • w) a : ℝ) : ℂ) * v (m, a)) *
              cexp (-I * ((om0 / cp : ℝ) : ℂ) * (⟪‖w‖⁻¹ • w, r m⟫ : ℂ))‖ ^ 2 +
          (3 / 2 * (2 * (cp / cs) ^ 3 / (1 + 2 * (cp / cs) ^ 3))) *
            ∑ a : Fin 3,
              ‖(∑ m : Fin N, v (m, a) * cexp (-I * ((om0 / cs : ℝ) : ℂ) * (⟪‖w‖⁻¹ • w, r m⟫ : ℂ))) -
                (∑ b : Fin 3, (((‖w‖⁻¹ • w) b : ℝ) : ℂ) *
                  (∑ m : Fin N, v (m, b) * cexp (-I * ((om0 / cs : ℝ) : ℂ) * (⟪‖w‖⁻¹ • w, r m⟫ : ℂ)))) *
                  (((‖w‖⁻¹ • w) a : ℝ) : ℂ)‖ ^ 2) := by
  have hFL := (foldy_lax_vector_form rho0 cp cs om0 om0 1 hrho0 hcp hcs hom0 hom0 one_pos r hr).2.1
  set G : Matrix (Idx N) (Idx N) ℂ := greenMatrix rho0 cp cs om0 r
  set wp : ℝ := 1 / (1 + 2 * (cp / cs) ^ 3)
  set ws : ℝ := 2 * (cp / cs) ^ 3 / (1 + 2 * (cp / cs) ^ 3)
  have hden_pos : 0 < 1 + 2 * (cp / cs) ^ 3 := by positivity
  have hwp_ws : wp + ws = 1 := by
    dsimp [wp, ws]; field_simp [hden_pos.ne']
  set kp : ℝ := om0 / cp
  set ks : ℝ := om0 / cs
  -- Step 1: Symmetry of G: G p q = G q p
  have hGsymm : ∀ p q : Idx N, G p q = G q p := by
    intro ⟨m, a⟩ ⟨n, b⟩
    rw [hFL m n a b, hFL n m b a]
    by_cases hmn : m = n
    · subst hmn; simp [eq_comm]
    · have hnm : n ≠ m := Ne.symm hmn
      simp only [hmn, hnm, ↓reduceIte, zero_add]
      have hneg : r n - r m = -(r m - r n) := by abel
      have houter_neg : ∀ x : Space, outerC (-x) b a = outerC x a b := by
        intro x; simp [outerC, Matrix.vecMulVec_apply]; ring
      have haux_neg : ∀ x : Space, auxF (-x) b a = auxF x a b := by
        intro x
        simp only [auxF, norm_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          smul_eq_mul, houter_neg, eq_comm]
      have hcomp_symm : compressivePart cp om0 (r n - r m) b a = compressivePart cp om0 (r m - r n) a b := by
        rw [hneg]; unfold compressivePart
        simp only [norm_neg, smul_neg, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
          smul_eq_mul, haux_neg, eq_comm]
      have hshear_symm : shearPart cs om0 (r n - r m) b a = shearPart cs om0 (r m - r n) a b := by
        rw [hneg]; unfold shearPart
        simp only [norm_neg, smul_neg, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
          smul_eq_mul, haux_neg, eq_comm]
      rw [hcomp_symm, hshear_symm]
  -- Step 2: Im(G) entrywise as spherical average
  have hGim : ∀ (m n : Fin N) (a b : Fin 3),
      ((G (m, a) (n, b)).im : ℂ) =
      ((3 * wp : ℝ) : ℂ) * sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (kp : ℂ) * (⟪u, r m - r n⟫ : ℂ))) +
      ((3 / 2 * ws : ℝ) : ℂ) * sphAvg (fun u => ((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
        cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ))) := by
    intro m n a b
    have h1 := sphAvg_compressive_im cp om0 hcp hom0 (r m - r n) a b
    have h2 := sphAvg_shear_im cs om0 hcs hom0 (r m - r n) a b
    rw [hFL m n a b]
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, sub_self, add_zero] at h1 h2 ⊢
      have h1' : ((3 * wp : ℝ) : ℂ) * sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (kp : ℂ) * (⟪u, 0⟫ : ℂ))) =
          (wp : ℂ) * (if a = b then (1 : ℂ) else 0) := by
        push_cast; rw [mul_comm (3 : ℂ) (wp : ℂ), mul_assoc]; rw [show kp = om0 / cp from rfl, h1]
      have h2' : ((3 / 2 * ws : ℝ) : ℂ) * sphAvg (fun u => ((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
          cexp (I * (ks : ℂ) * (⟪u, 0⟫ : ℂ))) = (ws : ℂ) * (if a = b then (1 : ℂ) else 0) := by
        push_cast; rw [mul_comm (3 / 2 : ℂ) (ws : ℂ), mul_assoc]; rw [show ks = om0 / cs from rfl, h2]
      rw [h1', h2', ← add_mul, ← Complex.ofReal_add, hwp_ws, Complex.ofReal_one, one_mul]
      split_ifs <;> simp
    · have hne : r m - r n ≠ 0 := sub_ne_zero.mpr (fun h => hmn (hr h))
      simp only [hmn, hne, ↓reduceIte, zero_add] at h1 h2 ⊢
      have h1' : ((3 * wp : ℝ) : ℂ) * sphAvg (fun u => (u a : ℂ) * (u b : ℂ) * cexp (I * (kp : ℂ) * (⟪u, r m - r n⟫ : ℂ))) =
          (wp : ℂ) * ((compressivePart cp om0 (r m - r n) a b).im : ℂ) := by
        push_cast; rw [mul_comm (3 : ℂ) (wp : ℂ), mul_assoc]; rw [show kp = om0 / cp from rfl, h1]
      have h2' : ((3 / 2 * ws : ℝ) : ℂ) * sphAvg (fun u => ((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
          cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ))) =
          (ws : ℂ) * ((shearPart cs om0 (r m - r n) a b).im : ℂ) := by
        push_cast; rw [mul_comm (3 / 2 : ℂ) (ws : ℂ), mul_assoc]; rw [show ks = om0 / cs from rfl, h2]
      rw [h1', h2', Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul]
      dsimp [wp, ws]
      push_cast
      ring
  -- Step 3: Quadratic form identity
  have hquad_eig : ((lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Idx N, ∑ q : Idx N, star (v p) * ((G p q).im : ℂ) * v q := by
    have h1 : ∑ p : Idx N, ∑ q : Idx N, star (v p) * G p q * v q =
        lam * ((∑ p : Idx N, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      have hlhs : ∑ p : Idx N, ∑ q : Idx N, star (v p) * G p q * v q =
          ∑ p : Idx N, star (v p) * (G.mulVec v) p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hlhs, heig]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Complex.ofReal_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hnsq : star (v p) * v p = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; simp
      linear_combination lam * hnsq
    have hsymm_real : ∀ M : Idx N → Idx N → ℝ, (∀ p q, M p q = M q p) →
        (∑ p : Idx N, ∑ q : Idx N, star (v p) * (M p q : ℂ) * v q).im = 0 := by
      intro M hM
      have hconj : starRingEnd ℂ (∑ p : Idx N, ∑ q : Idx N, starRingEnd ℂ (v p) * (M p q : ℂ) * v q) =
          ∑ p : Idx N, ∑ q : Idx N, starRingEnd ℂ (v p) * (M p q : ℂ) * v q := by
        simp only [map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [hM q p]; ring
      have him := congr_arg Complex.im hconj
      rw [Complex.conj_im] at him
      have h0 : (∑ p : Idx N, ∑ q : Idx N, starRingEnd ℂ (v p) * (M p q : ℂ) * v q).im = 0 := by linarith
      simpa only [Complex.star_def] using h0
    have hreal_part := hsymm_real (fun p q => (G p q).re) (fun p q => by rw [hGsymm p q])
    have him_part_real := hsymm_real (fun p q => (G p q).im) (fun p q => by rw [hGsymm p q])
    have hsplit : ∑ p : Idx N, ∑ q : Idx N, star (v p) * G p q * v q =
        (∑ p : Idx N, ∑ q : Idx N, star (v p) * ((G p q).re : ℂ) * v q) +
        I * (∑ p : Idx N, ∑ q : Idx N, star (v p) * ((G p q).im : ℂ) * v q) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hGpq : G p q = ((G p q).re : ℂ) + I * ((G p q).im : ℂ) := by
        simpa [mul_comm I] using (Complex.re_add_im (G p q)).symm
      linear_combination (star (v p) * v q) * hGpq
    rw [hsplit] at h1
    have him1 := congr_arg Complex.im h1
    simp only [Complex.add_im, hreal_part, zero_add, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero] at him1
    apply Complex.ext
    · rw [Complex.ofReal_re, him1]
    · rw [Complex.ofReal_im, him_part_real]
  -- Step 4: Rewrite RHS as Gaussian integral of a nonnegative continuous function
  let fp : Space → ℂ := fun u =>
    ∑ m : Fin N, (∑ a : Fin 3, (u a : ℂ) * v (m, a)) * cexp (-I * (kp : ℂ) * (⟪u, r m⟫ : ℂ))
  let Vs : Space → Fin 3 → ℂ := fun u a =>
    ∑ m : Fin N, v (m, a) * cexp (-I * (ks : ℂ) * (⟪u, r m⟫ : ℂ))
  let Vperp : Space → Fin 3 → ℂ := fun u a =>
    Vs u a - (∑ b : Fin 3, (u b : ℂ) * Vs u b) * (u a : ℂ)
  let Qfun : Space → ℝ := fun u =>
    3 * wp * ‖fp u‖ ^ 2 + (3 / 2 * ws) * ∑ a : Fin 3, ‖Vperp u a‖ ^ 2
  have hquad_int : lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 =
      gaussZ⁻¹ * ∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) := by
    have hC : ∑ p : Idx N, ∑ q : Idx N, star (v p) * ((G p q).im : ℂ) * v q =
        sphAvg (fun u => (Qfun u : ℂ)) := by
      have hlhs_eq : ∑ p : Idx N, ∑ q : Idx N, star (v p) * ((G p q).im : ℂ) * v q =
          ((gaussZ : ℝ) : ℂ)⁻¹ * ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
            (∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
              star (v (m, a)) * v (n, b) *
                (((3 * wp : ℝ) : ℂ) * (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                    cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * (((if a = b then (1 : ℂ) else 0) -
                    ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                    cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))))) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, hGim]
        have hterm_int : ∀ (m : Fin N) (a : Fin 3) (n : Fin N) (b : Fin 3),
            Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) *
              (((if a = b then (1 : ℂ) else 0) - ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))) volume := by
          intro m a n b
          have h1 := ((sphAvg_integrable_exp ks (r m - r n)).const_mul (if a = b then (1 : ℂ) else 0)).sub
            (sphAvg_integrable_coord_exp ks (r m - r n) a b)
          refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
          change (if a = b then (1 : ℂ) else 0) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
            cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) -
            (Real.exp (-‖w‖ ^ 2) : ℂ) * (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
              cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) = _
          ring
        have hint : ∀ (m : Fin N) (a : Fin 3) (n : Fin N) (b : Fin 3),
            Integrable (fun w : Space => (Real.exp (-‖w‖ ^ 2) : ℂ) *
              (star (v (m, a)) * v (n, b) *
                (((3 * wp : ℝ) : ℂ) * (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                    cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * (((if a = b then (1 : ℂ) else 0) -
                    ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                    cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))))) volume := by
          intro m a n b
          have hp := (sphAvg_integrable_coord_exp kp (r m - r n) a b).const_mul ((3 * wp : ℝ) : ℂ)
          have hs := (hterm_int m a n b).const_mul ((3 / 2 * ws : ℝ) : ℂ)
          refine ((hp.add hs).const_mul (star (v (m, a)) * v (n, b))).congr
            (Filter.Eventually.of_forall fun w => ?_)
          change star (v (m, a)) * v (n, b) *
            (((3 * wp : ℝ) : ℂ) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
              (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))) +
            ((3 / 2 * ws : ℝ) : ℂ) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
              (((if a = b then (1 : ℂ) else 0) - ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))))) = _
          ring
        have hpull_sums : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
            (∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
              star (v (m, a)) * v (n, b) *
                (((3 * wp : ℝ) : ℂ) * (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                    cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * (((if a = b then (1 : ℂ) else 0) -
                    ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                    cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))))) =
            ∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
              star (v (m, a)) * v (n, b) *
                (((3 * wp : ℝ) : ℂ) * (∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
                    (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                      cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * (∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
                    (((if a = b then (1 : ℂ) else 0) - ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                      cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))))) := by
          simp_rw [Finset.mul_sum]
          rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun a _ =>
            integrable_finset_sum _ (fun n _ => integrable_finset_sum _ (fun b _ => hint m a n b))))]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun n _ =>
            integrable_finset_sum _ (fun b _ => hint m a n b)))]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_finset_sum _ (fun n _ => integrable_finset_sum _ (fun b _ => hint m a n b))]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_finset_sum _ (fun b _ => hint m a n b)]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hp := (sphAvg_integrable_coord_exp kp (r m - r n) a b).const_mul ((3 * wp : ℝ) : ℂ)
          have hhs := (hterm_int m a n b).const_mul ((3 / 2 * ws : ℝ) : ℂ)
          have hrew : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) *
              (star (v (m, a)) * v (n, b) *
                (((3 * wp : ℝ) : ℂ) * (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                    cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * (((if a = b then (1 : ℂ) else 0) -
                    ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                    cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ))))) =
              star (v (m, a)) * v (n, b) *
                (∫ w : Space, (((3 * wp : ℝ) : ℂ) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
                    (((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ) *
                      cexp (I * (kp : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))) +
                  ((3 / 2 * ws : ℝ) : ℂ) * ((Real.exp (-‖w‖ ^ 2) : ℂ) *
                    (((if a = b then (1 : ℂ) else 0) - ((‖w‖⁻¹ • w) a : ℂ) * ((‖w‖⁻¹ • w) b : ℂ)) *
                      cexp (I * (ks : ℂ) * (⟪‖w‖⁻¹ • w, r m - r n⟫ : ℂ)))))) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun w => by dsimp only; ring)
          rw [hrew, integral_add hp hhs, integral_const_mul, integral_const_mul]
        rw [hpull_sums]
        simp_rw [Finset.mul_sum, sphAvg]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hlhs_eq]
      unfold sphAvg
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
        have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space))] with w hw
      congr 1
      set u : Space := ‖w‖⁻¹ • w
      have hu_norm1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        rw [← space_norm_sq_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_pow]
      have hu_sum : ∑ a : Fin 3, (u a : ℂ) * (u a : ℂ) = 1 := by
        rw [Fin.sum_univ_three]
        have := congr_arg (fun r : ℝ => (r : ℂ)) hu_norm1
        push_cast at this; linear_combination this
      have hlong : ((‖fp u‖ ^ 2 : ℝ) : ℂ) =
          ∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
            star (v (m, a)) * v (n, b) * ((u a : ℂ) * (u b : ℂ) * cexp (I * (kp : ℂ) * (⟪u, r m - r n⟫ : ℂ))) := by
        have hnsq : ((‖fp u‖ ^ 2 : ℝ) : ℂ) = star (fp u) * fp u := by
          rw [Complex.star_def, Complex.conj_mul']; simp
        rw [hnsq]
        dsimp [fp]
        simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
        have hexp_conj : ∀ m : Fin N, (starRingEnd ℂ) (cexp (-I * (kp : ℂ) * (⟪u, r m⟫ : ℂ))) =
            cexp (I * (kp : ℂ) * (⟪u, r m⟫ : ℂ)) := by
          intro m
          rw [← Complex.exp_conj]
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp_rw [hexp_conj, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => ?_
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
        have : -(I * (kp : ℂ) * (⟪u, r n⟫ : ℂ)) = -I * (kp : ℂ) * (⟪u, r n⟫ : ℂ) := by ring
        rw [this]
        ring
      have htrans : ((∑ a : Fin 3, ‖Vperp u a‖ ^ 2 : ℝ) : ℂ) =
          ∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
            star (v (m, a)) * v (n, b) *
              (((if a = b then (1 : ℂ) else 0) - (u a : ℂ) * (u b : ℂ)) *
                cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ))) := by
        have hperp_id : ((∑ a : Fin 3, ‖Vperp u a‖ ^ 2 : ℝ) : ℂ) =
            (∑ a : Fin 3, star (Vs u a) * Vs u a) -
            star (∑ a : Fin 3, (u a : ℂ) * Vs u a) * (∑ b : Fin 3, (u b : ℂ) * Vs u b) := by
          rw [Complex.ofReal_sum]
          have h1 : ∀ a : Fin 3, ((‖Vperp u a‖ ^ 2 : ℝ) : ℂ) = star (Vperp u a) * Vperp u a := by
            intro a; rw [Complex.star_def, Complex.conj_mul']; simp
          simp_rw [h1]
          set s : ℂ := ∑ b : Fin 3, (u b : ℂ) * Vs u b
          have h2 : ∑ a : Fin 3, star (Vs u a - s * (u a : ℂ)) * (Vs u a - s * (u a : ℂ)) =
              (∑ a : Fin 3, star (Vs u a) * Vs u a) -
              s * (∑ a : Fin 3, star (Vs u a) * (u a : ℂ)) -
              star s * (∑ a : Fin 3, (u a : ℂ) * Vs u a) +
              star s * s * (∑ a : Fin 3, (u a : ℂ) * (u a : ℂ)) := by
            simp only [map_sub, map_mul, Complex.star_def, Complex.conj_ofReal, sub_mul, mul_sub,
              Finset.sum_sub_distrib, Finset.mul_sum]
            have hA : ∑ a : Fin 3, (starRingEnd ℂ) (Vs u a) * (s * (u a : ℂ)) =
                ∑ a : Fin 3, s * ((starRingEnd ℂ) (Vs u a) * (u a : ℂ)) :=
              Finset.sum_congr rfl fun a _ => by ring
            have hB : ∑ a : Fin 3, (starRingEnd ℂ) s * (u a : ℂ) * Vs u a =
                ∑ a : Fin 3, (starRingEnd ℂ) s * ((u a : ℂ) * Vs u a) :=
              Finset.sum_congr rfl fun a _ => by ring
            have hC : ∑ a : Fin 3, (starRingEnd ℂ) s * (u a : ℂ) * (s * (u a : ℂ)) =
                ∑ a : Fin 3, (starRingEnd ℂ) s * s * ((u a : ℂ) * (u a : ℂ)) :=
              Finset.sum_congr rfl fun a _ => by ring
            rw [hA, hB, hC]
            ring
          have hs_conj : ∑ a : Fin 3, star (Vs u a) * (u a : ℂ) = star s := by
            simp only [s, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
            refine Finset.sum_congr rfl fun a _ => by ring
          have hgoal : ∑ a : Fin 3, star (Vperp u a) * Vperp u a =
              ∑ a : Fin 3, star (Vs u a - s * (u a : ℂ)) * (Vs u a - s * (u a : ℂ)) := rfl
          rw [hgoal, h2, hs_conj, hu_sum]
          ring
        rw [hperp_id]
        have hexp_conj : ∀ m : Fin N, (starRingEnd ℂ) (cexp (-I * (ks : ℂ) * (⟪u, r m⟫ : ℂ))) =
            cexp (I * (ks : ℂ) * (⟪u, r m⟫ : ℂ)) := by
          intro m
          rw [← Complex.exp_conj]
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hterm1 : ∑ a : Fin 3, star (Vs u a) * Vs u a =
            ∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
              star (v (m, a)) * v (n, b) * ((if a = b then (1 : ℂ) else 0) * cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ))) := by
          dsimp [Vs]
          simp only [map_sum, map_mul, Complex.star_def, hexp_conj]
          have h1 : ∀ a : Fin 3,
              (∑ m : Fin N, (starRingEnd ℂ) (v (m, a)) * cexp (I * (ks : ℂ) * (⟪u, r m⟫ : ℂ))) *
              (∑ n : Fin N, v (n, a) * cexp (-I * (ks : ℂ) * (⟪u, r n⟫ : ℂ))) =
              ∑ m : Fin N, ∑ n : Fin N, (starRingEnd ℂ) (v (m, a)) * v (n, a) *
                cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ)) := by
            intro a
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
            have : -(I * (ks : ℂ) * (⟪u, r n⟫ : ℂ)) = -I * (ks : ℂ) * (⟪u, r n⟫ : ℂ) := by ring
            rw [this]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
          simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul]
        have hterm2 : star (∑ a : Fin 3, (u a : ℂ) * Vs u a) * (∑ b : Fin 3, (u b : ℂ) * Vs u b) =
            ∑ m : Fin N, ∑ a : Fin 3, ∑ n : Fin N, ∑ b : Fin 3,
              star (v (m, a)) * v (n, b) * ((u a : ℂ) * (u b : ℂ) * cexp (I * (ks : ℂ) * (⟪u, r m - r n⟫ : ℂ))) := by
          dsimp [Vs]
          simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, hexp_conj]
          have hL : ∑ a : Fin 3, (u a : ℂ) * ∑ m : Fin N, (starRingEnd ℂ) (v (m, a)) * cexp (I * (ks : ℂ) * (⟪u, r m⟫ : ℂ)) =
              ∑ m : Fin N, ∑ a : Fin 3, (u a : ℂ) * (starRingEnd ℂ) (v (m, a)) * cexp (I * (ks : ℂ) * (⟪u, r m⟫ : ℂ)) := by
            simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
          have hR : ∑ b : Fin 3, (u b : ℂ) * ∑ n : Fin N, v (n, b) * cexp (-I * (ks : ℂ) * (⟪u, r n⟫ : ℂ)) =
              ∑ n : Fin N, ∑ b : Fin 3, (u b : ℂ) * v (n, b) * cexp (-I * (ks : ℂ) * (⟪u, r n⟫ : ℂ)) := by
            simp_rw [Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
          rw [hL, hR, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
          have : -(I * (ks : ℂ) * (⟪u, r n⟫ : ℂ)) = -I * (ks : ℂ) * (⟪u, r n⟫ : ℂ) := by ring
          rw [this]; ring
        rw [hterm1, hterm2]
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => by ring
      dsimp [Qfun]
      conv_rhs => simp only [Complex.ofReal_add, Complex.ofReal_mul]; rw [hlong, htrans]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun b _ => by
          simp only [Complex.ofReal_mul, Complex.star_def]; ring
    rw [hC] at hquad_eig
    unfold sphAvg at hquad_eig
    have hre := congr_arg Complex.re hquad_eig
    have hint_real : ∫ w : Space, (Real.exp (-‖w‖ ^ 2) : ℂ) * (Qfun (‖w‖⁻¹ • w) : ℂ) =
        ((∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) : ℝ) : ℂ) := by
      have h : ∫ w : Space, ((Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) : ℝ) : ℂ) =
          ((∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (f := fun w : Space => Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w)) (μ := volume)
      rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => by simp [Complex.ofReal_mul])
    dsimp only at hre
    rw [hint_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hre
    simpa only [Complex.ofReal_re] using hre
  exact hquad_int

theorem solution {N : ℕ} (rho0 cp cs om0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom0 : 0 < om0)
    (r : Fin N → Space) (hr : Function.Injective r)
    (lam : ℂ) (v : Idx N → ℂ) (hv : v ≠ 0)
    (heig : (greenMatrix rho0 cp cs om0 r).mulVec v = lam • v) :
    0 < lam.im := by
  set wp : ℝ := 1 / (1 + 2 * (cp / cs) ^ 3)
  set ws : ℝ := 2 * (cp / cs) ^ 3 / (1 + 2 * (cp / cs) ^ 3)
  have hden_pos : 0 < 1 + 2 * (cp / cs) ^ 3 := by positivity
  have hwp_pos : 0 < wp := by positivity
  have hws_pos : 0 < ws := by positivity
  set kp : ℝ := om0 / cp
  set ks : ℝ := om0 / cs
  have hkp : 0 < kp := div_pos hom0 hcp
  have hks : 0 < ks := div_pos hom0 hcs
  have hv_sq_pos : 0 < ∑ p : Idx N, ‖v p‖ ^ 2 := by
    have hex : ∃ p : Idx N, v p ≠ 0 := by
      by_contra h; exact hv (funext fun p => by by_contra hp; exact h ⟨p, hp⟩)
    obtain ⟨p0, hp0⟩ := hex
    exact Finset.sum_pos' (fun p _ => sq_nonneg _) ⟨p0, Finset.mem_univ p0, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp0)⟩
  let fp : Space → ℂ := fun u =>
    ∑ m : Fin N, (∑ a : Fin 3, (u a : ℂ) * v (m, a)) * cexp (-I * (kp : ℂ) * (⟪u, r m⟫ : ℂ))
  let Vs : Space → Fin 3 → ℂ := fun u a =>
    ∑ m : Fin N, v (m, a) * cexp (-I * (ks : ℂ) * (⟪u, r m⟫ : ℂ))
  let Vperp : Space → Fin 3 → ℂ := fun u a =>
    Vs u a - (∑ b : Fin 3, (u b : ℂ) * Vs u b) * (u a : ℂ)
  let Qfun : Space → ℝ := fun u =>
    3 * wp * ‖fp u‖ ^ 2 + (3 / 2 * ws) * ∑ a : Fin 3, ‖Vperp u a‖ ^ 2
  have hQ_nonneg : ∀ u : Space, 0 ≤ Qfun u := fun u => by
    dsimp [Qfun]; positivity
  have hquad_int : lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 =
      gaussZ⁻¹ * ∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) :=
    greenMatrix_quad_form_eq_sphAvg rho0 cp cs om0 hrho0 hcp hcs hom0 r hr lam v heig
  -- Step 5: Suppose lam.im ≤ 0 → integral = 0 → Qfun vanishes on S²!
  by_contra hnotpos
  have hle0 : lam.im ≤ 0 := not_lt.mp hnotpos
  have hint_nonneg : 0 ≤ ∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) :=
    integral_nonneg (fun w => mul_nonneg (Real.exp_pos _).le (hQ_nonneg _))
  have hprod_le : lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle0 hv_sq_pos.le
  have hprod_ge : 0 ≤ lam.im * ∑ p : Idx N, ‖v p‖ ^ 2 := by
    rw [hquad_int]; exact mul_nonneg (inv_nonneg.mpr gaussZ_pos.le) hint_nonneg
  have hint_zero : ∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) = 0 := by
    have h0 : gaussZ⁻¹ * ∫ w : Space, Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero gaussZ_pos.ne')
  have hQcont : Continuous Qfun := by
    have hfp : Continuous fp := by
      refine continuous_finset_sum _ fun m _ => Continuous.mul ?_ ?_
      · exact continuous_finset_sum _ fun a _ =>
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)).mul continuous_const
      · exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    have hVs : ∀ a : Fin 3, Continuous (fun u => Vs u a) := fun a =>
      continuous_finset_sum _ fun m _ => continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
    have hVp : ∀ a : Fin 3, Continuous (fun u => Vperp u a) := fun a =>
      (hVs a).sub ((continuous_finset_sum _ fun b _ =>
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) b)).mul (hVs b)).mul
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a)))
    exact (continuous_const.mul ((continuous_norm.comp hfp).pow 2)).add
      (continuous_const.mul (continuous_finset_sum _ fun a _ => (continuous_norm.comp (hVp a)).pow 2))
  have hcont_prod : ContinuousOn (fun w : Space => Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w)) ({0}ᶜ) :=
    (Continuous.continuousOn (by fun_prop)).mul (hQcont.comp_continuousOn continuousOn_unitVec)
  have hQ_int : Integrable (fun w : Space => Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w)) volume := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn hQcont.continuousOn
    refine (integrable_exp_neg_norm_sq.const_mul (max M 0)).mono ?_ ?_
    · have hae : AEStronglyMeasurable _ (volume.restrict ({0}ᶜ : Set Space)) :=
        hcont_prod.aestronglyMeasurable (isClosed_singleton.isOpen_compl).measurableSet
      have hrest : volume.restrict ({0}ᶜ : Set Space) = volume :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by
          have : {w : Space | w ∉ ({0}ᶜ : Set Space)} = {0} := by ext w; simp
          rw [this]; exact measure_singleton (0 : Space)))
      rwa [hrest] at hae
    · filter_upwards [ae_iff.mpr (show volume {w : Space | ¬ w ≠ 0} = 0 by
        have : {w : Space | ¬ w ≠ 0} = {0} := by ext w; simp
        rw [this]; exact measure_singleton (0 : Space))] with w hw
      have hmem : ‖w‖⁻¹ • w ∈ Metric.closedBall (0 : Space) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hbd : Qfun (‖w‖⁻¹ • w) ≤ max M 0 := by
        have h1 := hM _ hmem
        rw [Real.norm_of_nonneg (hQ_nonneg _)] at h1
        exact h1.trans (le_max_left M 0)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hQ_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg (le_max_right M 0) (Real.exp_pos _).le), mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
  have hae_zero : (fun w : Space => Real.exp (-‖w‖ ^ 2) * Qfun (‖w‖⁻¹ • w)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => mul_nonneg (Real.exp_pos _).le (hQ_nonneg _)) hQ_int).mp hint_zero
  have hQ_unit_zero : ∀ u : Space, ‖u‖ = 1 → Qfun u = 0 := by
    intro u hu
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    have hzero_at_u := eq_zero_of_continuousOn_of_ae_zero hcont_prod hae_zero hu_ne
    rw [hu, inv_one, one_smul] at hzero_at_u
    exact (mul_eq_zero.mp hzero_at_u).resolve_left (Real.exp_pos _).ne'
  have hfp_zero : ∀ u : Space, ‖u‖ = 1 → fp u = 0 := by
    intro u hu
    have h0 := hQ_unit_zero u hu
    dsimp [Qfun] at h0
    have hsum_nn : 0 ≤ ∑ a : Fin 3, ‖Vperp u a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h1 : ‖fp u‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hVperp_zero : ∀ u : Space, ‖u‖ = 1 → ∀ a : Fin 3, Vperp u a = 0 := by
    intro u hu a
    have h0 := hQ_unit_zero u hu
    dsimp [Qfun] at h0
    have hsum_nn : 0 ≤ ∑ b : Fin 3, ‖Vperp u b‖ ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    have hsum0 : ∑ b : Fin 3, ‖Vperp u b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖fp u‖]
    have ha0 : ‖Vperp u a‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
  -- Step 6: Separating direction + Identity Theorem + exponential peeling
  obtain ⟨ev, hev_norm, hev_inj⟩ := exists_separating_unit_vec r hr
  obtain ⟨eu, ew, heu_norm, hew_norm, heu_ev, hew_ev, heu_ew⟩ := exists_orthonormal_frame ev hev_norm
  have hev_eu : ⟪ev, eu⟫ = 0 := by rw [real_inner_comm, heu_ev]
  have hew_eu : ⟪ew, eu⟫ = 0 := by rw [real_inner_comm, heu_ew]
  let a_coord : Fin N → ℝ := fun m => ⟪eu, r m⟫
  let b_coord : Fin N → ℝ := fun m => ⟪ev, r m⟫
  let cu : Fin N → ℂ := fun m => ∑ a : Fin 3, (eu a : ℂ) * v (m, a)
  let cv : Fin N → ℂ := fun m => ∑ a : Fin 3, (ev a : ℂ) * v (m, a)
  let cw : Fin N → ℂ := fun m => ∑ a : Fin 3, (ew a : ℂ) * v (m, a)
  have hcircle_norm : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ θ : ℝ, ‖(sgn * Real.cos θ) • eu + Real.sin θ • ev‖ = 1 := by
    intro sgn hsgn θ
    have hsq : ‖(sgn * Real.cos θ) • eu + Real.sin θ • ev‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, heu_norm, hev_norm, heu_ev, hev_eu]
      have := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg ((sgn * Real.cos θ) • eu + Real.sin θ • ev)]
  have hlong_entire : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ z : ℂ,
      ∑ m : Fin N, ((sgn : ℂ) * cu m * Complex.cos z + cv m * Complex.sin z) *
        cexp (-I * (kp : ℂ) * ((sgn : ℂ) * (a_coord m : ℂ) * Complex.cos z +
          (b_coord m : ℂ) * Complex.sin z)) = 0 := by
    intro sgn hsgn
    apply analytic_zero_of_real_zero
    · refine Differentiable.fun_sum fun m _ => Differentiable.mul ?_ ?_
      · exact ((differentiable_const _).mul Complex.differentiable_cos).add
          ((differentiable_const _).mul Complex.differentiable_sin)
      · exact Complex.differentiable_exp.comp ((differentiable_const _).mul
          (((differentiable_const _).mul Complex.differentiable_cos).add
            ((differentiable_const _).mul Complex.differentiable_sin)))
    · intro θ
      have h0 := hfp_zero ((sgn * Real.cos θ) • eu + Real.sin θ • ev) (hcircle_norm sgn hsgn θ)
      rw [← h0]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      · dsimp [cu, cv]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      · congr 1
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, a_coord, b_coord, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
  have hcuv_zero : ∀ m : Fin N, cu m = 0 ∧ cv m = 0 := by
    refine exponential_sum_peeling_pair hkp a_coord b_coord hev_inj cu cv ?_ ?_
    · intro z; simpa using hlong_entire 1 (by norm_num) z
    · intro z
      have h := hlong_entire (-1) (by norm_num) z
      simpa using h
  have htrans_sgn : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ z : ℂ,
      ∑ m : Fin N, cw m * cexp (-I * (ks : ℂ) * ((sgn : ℂ) * (a_coord m : ℂ) * Complex.cos z +
        (b_coord m : ℂ) * Complex.sin z)) = 0 := by
    intro sgn hsgn
    apply analytic_zero_of_real_zero
    · refine Differentiable.fun_sum fun m _ => (differentiable_const _).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul
          (((differentiable_const _).mul Complex.differentiable_cos).add
            ((differentiable_const _).mul Complex.differentiable_sin))))
    · intro θ
      set kvec : Space := (sgn * Real.cos θ) • eu + Real.sin θ • ev
      have hk_norm : ‖kvec‖ = 1 := hcircle_norm sgn hsgn θ
      have hk_ew : ∑ a : Fin 3, (ew a : ℂ) * (kvec a : ℂ) = 0 := by
        have hreal : ⟪ew, kvec⟫ = 0 := by
          dsimp [kvec]
          rw [inner_add_right, inner_smul_right, inner_smul_right, hew_eu, hew_ev]
          ring
        rw [space_inner_eq] at hreal
        rw [Fin.sum_univ_three]
        have := congr_arg (fun r : ℝ => (r : ℂ)) hreal
        push_cast at this; exact this
      have hdot0 : ∑ a : Fin 3, (ew a : ℂ) * Vperp kvec a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hVperp_zero kvec hk_norm a, mul_zero]
      have hdot_eq : ∑ a : Fin 3, (ew a : ℂ) * Vperp kvec a = ∑ a : Fin 3, (ew a : ℂ) * Vs kvec a := by
        dsimp [Vperp]
        simp only [mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ a : Fin 3, (ew a : ℂ) * ((∑ b : Fin 3, (kvec b : ℂ) * Vs kvec b) * (kvec a : ℂ)) = 0 := by
          have : ∑ a : Fin 3, (ew a : ℂ) * ((∑ b : Fin 3, (kvec b : ℂ) * Vs kvec b) * (kvec a : ℂ)) =
              (∑ b : Fin 3, (kvec b : ℂ) * Vs kvec b) * (∑ a : Fin 3, (ew a : ℂ) * (kvec a : ℂ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [this, hk_ew, mul_zero]
        rw [h2, sub_zero]
      rw [hdot_eq] at hdot0
      rw [← hdot0]
      dsimp [cw, Vs]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
      have hexp_eq : cexp (-I * (ks : ℂ) * ((sgn : ℂ) * (a_coord m : ℂ) * Complex.cos (θ : ℂ) +
          (b_coord m : ℂ) * Complex.sin (θ : ℂ))) = cexp (-I * (ks : ℂ) * (⟪kvec, r m⟫ : ℂ)) := by
        congr 1; congr 1
        dsimp [kvec]
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, a_coord, b_coord, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [hexp_eq]; ring
  have hcw_zero : ∀ m : Fin N, cw m = 0 := by
    have hplus : ∀ z : ℂ, ∑ m : Fin N, (cw m * Complex.cos z + (0 : ℂ) * Complex.sin z) *
        cexp (-I * (ks : ℂ) * ((a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) = 0 := by
      intro z
      have h := htrans_sgn 1 (by norm_num) z
      simp only [Complex.ofReal_one, one_mul] at h
      have hrew : ∑ m : Fin N, (cw m * Complex.cos z + (0 : ℂ) * Complex.sin z) *
          cexp (-I * (ks : ℂ) * ((a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) =
          Complex.cos z * ∑ m : Fin N, cw m *
            cexp (-I * (ks : ℂ) * ((a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hrew, h, mul_zero]
    have hminus : ∀ z : ℂ, ∑ m : Fin N, (-cw m * Complex.cos z + (0 : ℂ) * Complex.sin z) *
        cexp (-I * (ks : ℂ) * (-(a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) = 0 := by
      intro z
      have h := htrans_sgn (-1) (by norm_num) z
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h
      have hrew : ∑ m : Fin N, (-cw m * Complex.cos z + (0 : ℂ) * Complex.sin z) *
          cexp (-I * (ks : ℂ) * (-(a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) =
          (-Complex.cos z) * ∑ m : Fin N, cw m *
            cexp (-I * (ks : ℂ) * (-(a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      have h' : ∑ m : Fin N, cw m *
            cexp (-I * (ks : ℂ) * (-(a_coord m : ℂ) * Complex.cos z + (b_coord m : ℂ) * Complex.sin z)) = 0 := by
        rw [← h]
        refine Finset.sum_congr rfl fun m _ => by congr 2; ring
      rw [hrew, h', mul_zero]
    exact fun m => (exponential_sum_peeling_pair hks a_coord b_coord hev_inj cw (fun _ => 0) hplus hminus m).1
  -- Step 7: Orthonormal basis reconstruction v = 0, contradicting hv
  have hv_zero : v = 0 := by
    let Q := frameIsometry eu ew ev heu_norm hew_norm hev_norm heu_ev hew_ev heu_ew
    have hQorth : ∀ a b : Fin 3, eu a * eu b + ew a * ew b + ev a * ev b = if a = b then 1 else 0 := by
      have hinner : ∀ x y : Space, ⟪x, eu⟫ * ⟪y, eu⟫ + ⟪x, ew⟫ * ⟪y, ew⟫ + ⟪x, ev⟫ * ⟪y, ev⟫ = ⟪x, y⟫ := by
        intro x y
        have h := Q.symm.inner_map_map x y
        have hsymm : ∀ w : Space, Q.symm w = mkSpace ⟪w, eu⟫ ⟪w, ew⟫ ⟪w, ev⟫ := fun _ => rfl
        rw [hsymm, hsymm, space_inner_eq] at h
        simpa only [mkSpace_apply] using h
      intro a b
      have hspec := hinner (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
      have hsingle : ∀ (i : Fin 3) (w : Space), ⟪EuclideanSpace.single i (1 : ℝ), w⟫ = w i := by
        intro i w; rw [EuclideanSpace.inner_single_left]; simp
      simp only [hsingle, EuclideanSpace.single_apply] at hspec
      simpa [eq_comm] using hspec
    funext ⟨m, a⟩
    have h1 := (hcuv_zero m).1
    have h2 := (hcuv_zero m).2
    have h3 := hcw_zero m
    have hlin : (eu a : ℂ) * cu m + (ew a : ℂ) * cw m + (ev a : ℂ) * cv m = v (m, a) := by
      dsimp [cu, cv, cw]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsum : ∑ b : Fin 3, ((eu a : ℂ) * ((eu b : ℂ) * v (m, b)) +
          (ew a : ℂ) * ((ew b : ℂ) * v (m, b)) + (ev a : ℂ) * ((ev b : ℂ) * v (m, b))) =
          ∑ b : Fin 3, (if a = b then (1 : ℂ) else 0) * v (m, b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hC := congr_arg (fun r : ℝ => (r : ℂ)) (hQorth a b)
        split_ifs at hC ⊢
        · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one] at hC
          linear_combination v (m, b) * hC
        · simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] at hC
          linear_combination v (m, b) * hC
      rw [hsum]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3] at hlin
    simpa using hlin.symm
  exact hv hv_zero
