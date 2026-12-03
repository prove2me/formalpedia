-- Prove2me | solution 1 for Arxiv1504_01000.relative_hellinger_unimodal_in_looks
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T21:01:17.853838+00:00
-- url     : https://prove2.me/submissions/9deadac4-296a-48f0-83d9-024561b86c62

import Mathlib
import Definitions.hex_5b.hex_17.Def_Arxiv1504_01000_Basic

open MeasureTheory Filter Topology Arxiv1504_01000
open scoped ComplexOrder

private lemma U3_mul_neg (θ : ℝ) : U3 θ * U3 (-θ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U3, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg]
  · ring_nf; exact Complex.cos_sq_add_sin_sq _
  · ring
  · ring
  · ring_nf; exact Complex.sin_sq_add_cos_sq _

private lemma U3_inv (θ : ℝ) : (U3 θ)⁻¹ = U3 (-θ) :=
  Matrix.inv_eq_right_inv (U3_mul_neg θ)

private lemma sigmaSq_one_formula (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 1 θ =
      Real.cos (2 * θ) ^ 2 * (T 1 1).re + Real.sin (2 * θ) ^ 2 * (T 2 2).re +
        2 * Real.cos (2 * θ) * Real.sin (2 * θ) * (T 1 2).re := by
  have h21 : (T 2 1).re = (T 1 2).re := by
    have h : star (T 1 2) = T 2 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT 2) 1
    rw [← h, Complex.star_def, Complex.conj_re]
  unfold sigmaSq rotT
  rw [U3_inv]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, U3,
    Real.cos_neg, Real.sin_neg, h21, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

private lemma sigmaSq_two_formula (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 2 θ =
      Real.sin (2 * θ) ^ 2 * (T 1 1).re + Real.cos (2 * θ) ^ 2 * (T 2 2).re -
        2 * Real.cos (2 * θ) * Real.sin (2 * θ) * (T 1 2).re := by
  have h21 : (T 2 1).re = (T 1 2).re := by
    have h : star (T 1 2) = T 2 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT 2) 1
    rw [← h, Complex.star_def, Complex.conj_re]
  unfold sigmaSq rotT
  rw [U3_inv]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, U3,
    Real.cos_neg, Real.sin_neg, h21, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

private lemma sigmaSq_add_eq (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.IsHermitian) (θ : ℝ) :
    sigmaSq T 1 θ + sigmaSq T 2 θ = (T 1 1).re + (T 2 2).re := by
  rw [sigmaSq_one_formula T hT θ, sigmaSq_two_formula T hT θ]
  have hs2 : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (2 * θ)]
  rw [hs2]
  ring

private lemma sigmaSq_one_pos (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) (θ : ℝ) :
    0 < sigmaSq T 1 θ := by
  let v : Fin 3 → ℂ := ![0, (Real.cos (2 * θ) : ℂ), (Real.sin (2 * θ) : ℂ)]
  have hv : v ≠ 0 := by
    intro h0
    have hc : Real.cos (2 * θ) = 0 := by
      have h1 : v 1 = 0 := congr_fun h0 1
      dsimp only [v, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact Complex.ofReal_eq_zero.mp h1
    have hs : Real.sin (2 * θ) = 0 := by
      have h2 : v 2 = 0 := congr_fun h0 2
      dsimp only [v, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
      exact Complex.ofReal_eq_zero.mp h2
    have hcs := Real.cos_sq_add_sin_sq (2 * θ)
    rw [hc, hs] at hcs
    norm_num at hcs
  have hpos := hT.dotProduct_mulVec_pos hv
  rw [Complex.lt_def] at hpos
  have hre : (star v ⬝ᵥ T.mulVec v).re = sigmaSq T 1 θ := by
    have h21 : (T 2 1).re = (T 1 2).re := by
      have h : star (T 1 2) = T 2 1 := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT.isHermitian 2) 1
      rw [← h, Complex.star_def, Complex.conj_re]
    rw [sigmaSq_one_formula T hT.isHermitian θ]
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h21,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  simpa [hre] using hpos.1

private lemma sigmaSq_two_pos (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) (θ : ℝ) :
    0 < sigmaSq T 2 θ := by
  let v : Fin 3 → ℂ := ![0, -(Real.sin (2 * θ) : ℂ), (Real.cos (2 * θ) : ℂ)]
  have hv : v ≠ 0 := by
    intro h0
    have hs : Real.sin (2 * θ) = 0 := by
      have h1 : v 1 = 0 := congr_fun h0 1
      dsimp only [v, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h1)
    have hc : Real.cos (2 * θ) = 0 := by
      have h2 : v 2 = 0 := congr_fun h0 2
      dsimp only [v, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at h2
      exact Complex.ofReal_eq_zero.mp h2
    have hcs := Real.cos_sq_add_sin_sq (2 * θ)
    rw [hc, hs] at hcs
    norm_num at hcs
  have hpos := hT.dotProduct_mulVec_pos hv
  rw [Complex.lt_def] at hpos
  have hre : (star v ⬝ᵥ T.mulVec v).re = sigmaSq T 2 θ := by
    have h21 : (T 2 1).re = (T 1 2).re := by
      have h : star (T 1 2) = T 2 1 := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hT.isHermitian 2) 1
      rw [← h, Complex.star_def, Complex.conj_re]
    rw [sigmaSq_two_formula T hT.isHermitian θ]
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h21,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  simpa [hre] using hpos.1

private lemma diag_one_pos (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) : 0 < (T 1 1).re := by
  have h := sigmaSq_one_pos T hT 0
  rw [sigmaSq_one_formula T hT.isHermitian 0] at h
  simpa using h

private lemma diag_two_pos (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef) : 0 < (T 2 2).re := by
  have h := sigmaSq_two_pos T hT 0
  rw [sigmaSq_two_formula T hT.isHermitian 0] at h
  simpa using h

private lemma am_gm_ratio_le_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2 * Real.sqrt (u * v) / (u + v) ≤ 1 := by
  rw [div_le_one (by linarith)]
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, mul_assoc, ← Real.sqrt_mul hu.le] at hsq
  linarith

private lemma am_gm_ratio_eq_one_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2 * Real.sqrt (u * v) / (u + v) = 1 ↔ u = v := by
  constructor
  · intro h
    rw [div_eq_one_iff_eq (by linarith)] at h
    have hsq : (Real.sqrt u - Real.sqrt v) ^ 2 = 0 := by
      rw [sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, mul_assoc, ← Real.sqrt_mul hu.le]
      linarith
    have hrt : Real.sqrt u = Real.sqrt v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have := congr_arg (fun x => x ^ 2) hrt
    rwa [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at this
  · rintro rfl
    rw [Real.sqrt_mul_self hu.le]
    field_simp [hu.ne']
    ring

theorem solution (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosDef)
    (L₀ : ℝ) (hL₀ : 0 < L₀) (φ : ℝ) (hφ : IsSelectedOA T L₀ φ) :
    ∃ Lm : ℝ, 0 < Lm ∧
      StrictMonoOn (fun L => deltaH T L φ) (Set.Ioc 0 Lm) ∧
      StrictAntiOn (fun L => deltaH T L φ) (Set.Ici Lm) ∧
      Tendsto (fun L => deltaH T L φ) atTop (𝓝 0) ∧
      deltaHm T φ = deltaH T Lm φ := by
  set a₂ : ℝ := 2 * Real.sqrt ((T 1 1).re * sigmaSq T 1 φ) / ((T 1 1).re + sigmaSq T 1 φ)
  set a₃ : ℝ := 2 * Real.sqrt ((T 2 2).re * sigmaSq T 2 φ) / ((T 2 2).re + sigmaSq T 2 φ)
  have h11 : 0 < (T 1 1).re := diag_one_pos T hT
  have h22 : 0 < (T 2 2).re := diag_two_pos T hT
  have hs1 : 0 < sigmaSq T 1 φ := sigmaSq_one_pos T hT φ
  have hs2 : 0 < sigmaSq T 2 φ := sigmaSq_two_pos T hT φ
  have ha₂_pos : 0 < a₂ := by positivity
  have ha₃_pos : 0 < a₃ := by positivity
  have ha₂_le : a₂ ≤ 1 := am_gm_ratio_le_one h11 hs1
  have ha₃_le : a₃ ≤ 1 := am_gm_ratio_le_one h22 hs2
  have hdelta : ∀ L : ℝ, deltaH T L φ = a₂ ^ L - a₃ ^ L := by
    intro L
    simp only [deltaH, dH, hellingerGamma, a₂, a₃]
    ring
  have ha₃_lt_a₂ : a₃ < a₂ := by
    have hsel : dH T L₀ 1 φ < dH T L₀ 2 φ := hφ.2
    have hpow : a₃ ^ L₀ < a₂ ^ L₀ := by
      simp only [dH, hellingerGamma] at hsel
      linarith
    exact (Real.rpow_lt_rpow_iff ha₃_pos.le ha₂_pos.le hL₀).mp hpow
  have ha₂_lt_one : a₂ < 1 := by
    refine lt_of_le_of_ne ha₂_le ?_
    intro hEq
    have h1eq : (T 1 1).re = sigmaSq T 1 φ := (am_gm_ratio_eq_one_iff h11 hs1).mp hEq
    have h2eq : (T 2 2).re = sigmaSq T 2 φ := by
      have htr := sigmaSq_add_eq T hT.isHermitian φ
      linarith
    have ha₃_eq : a₃ = 1 := (am_gm_ratio_eq_one_iff h22 hs2).mpr h2eq
    linarith
  set c₂ : ℝ := -Real.log a₂
  set c₃ : ℝ := -Real.log a₃
  have hc₂_pos : 0 < c₂ := by
    simp only [c₂, neg_pos]
    exact Real.log_neg ha₂_pos ha₂_lt_one
  have hc₂_lt_c₃ : c₂ < c₃ := by
    simp only [c₂, c₃, neg_lt_neg_iff]
    exact Real.log_lt_log ha₃_pos ha₃_lt_a₂
  have hc₃_pos : 0 < c₃ := hc₂_pos.trans hc₂_lt_c₃
  have hcdiff : 0 < c₃ - c₂ := sub_pos.mpr hc₂_lt_c₃
  have hdelta_exp : ∀ L : ℝ, deltaH T L φ = Real.exp (-c₂ * L) - Real.exp (-c₃ * L) := by
    intro L
    rw [hdelta L, Real.rpow_def_of_pos ha₂_pos, Real.rpow_def_of_pos ha₃_pos]
    simp [c₂, c₃]
  set f : ℝ → ℝ := fun L => Real.exp (-c₂ * L) - Real.exp (-c₃ * L)
  have hf_eq : (fun L => deltaH T L φ) = f := funext hdelta_exp
  have hderiv : ∀ L : ℝ, HasDerivAt f (-c₂ * Real.exp (-c₂ * L) + c₃ * Real.exp (-c₃ * L)) L := by
    intro L
    have h1 : HasDerivAt (fun x => Real.exp (-c₂ * x)) (Real.exp (-c₂ * L) * (-c₂ * 1)) L :=
      ((hasDerivAt_id L).const_mul (-c₂)).exp
    have h2 : HasDerivAt (fun x => Real.exp (-c₃ * x)) (Real.exp (-c₃ * L) * (-c₃ * 1)) L :=
      ((hasDerivAt_id L).const_mul (-c₃)).exp
    have hsub := h1.sub h2
    have hval : Real.exp (-c₂ * L) * (-c₂ * 1) - Real.exp (-c₃ * L) * (-c₃ * 1) =
        -c₂ * Real.exp (-c₂ * L) + c₃ * Real.exp (-c₃ * L) := by ring
    rwa [hval] at hsub
  have hf_cont : Continuous f := by
    fun_prop
  set Lm : ℝ := Real.log (c₃ / c₂) / (c₃ - c₂)
  have hLm_pos : 0 < Lm := by
    refine div_pos ?_ hcdiff
    exact Real.log_pos ((one_lt_div hc₂_pos).mpr hc₂_lt_c₃)
  have hderiv_pos : ∀ L < Lm, 0 < deriv f L := by
    intro L hL
    rw [(hderiv L).deriv]
    have hlt : (c₃ - c₂) * L < Real.log (c₃ / c₂) := by
      have hL' : L < Real.log (c₃ / c₂) / (c₃ - c₂) := hL
      rwa [lt_div_iff₀' hcdiff] at hL'
    have hexp : Real.exp ((c₃ - c₂) * L) < c₃ / c₂ := by
      calc Real.exp ((c₃ - c₂) * L) < Real.exp (Real.log (c₃ / c₂)) := Real.exp_lt_exp.mpr hlt
        _ = c₃ / c₂ := Real.exp_log (div_pos hc₃_pos hc₂_pos)
    have hmul : c₂ * Real.exp ((c₃ - c₂) * L) < c₃ := (lt_div_iff₀' hc₂_pos).mp hexp
    have hpos : 0 < Real.exp (-c₃ * L) * (c₃ - c₂ * Real.exp ((c₃ - c₂) * L)) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr hmul)
    have hid : Real.exp (-c₃ * L) * (c₃ - c₂ * Real.exp ((c₃ - c₂) * L)) =
        -c₂ * Real.exp (-c₂ * L) + c₃ * Real.exp (-c₃ * L) := by
      rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (-c₃ * L)) c₂, mul_assoc, ← Real.exp_add]
      have harg : -c₃ * L + (c₃ - c₂) * L = -c₂ * L := by ring
      rw [harg]
      ring
    linarith
  have hderiv_neg : ∀ L > Lm, deriv f L < 0 := by
    intro L hL
    rw [(hderiv L).deriv]
    have hgt : Real.log (c₃ / c₂) < (c₃ - c₂) * L := by
      have hL' : Real.log (c₃ / c₂) / (c₃ - c₂) < L := hL
      rwa [div_lt_iff₀' hcdiff] at hL'
    have hexp : c₃ / c₂ < Real.exp ((c₃ - c₂) * L) := by
      calc c₃ / c₂ = Real.exp (Real.log (c₃ / c₂)) := (Real.exp_log (div_pos hc₃_pos hc₂_pos)).symm
        _ < Real.exp ((c₃ - c₂) * L) := Real.exp_lt_exp.mpr hgt
    have hmul : c₃ < c₂ * Real.exp ((c₃ - c₂) * L) := (div_lt_iff₀' hc₂_pos).mp hexp
    have hneg : Real.exp (-c₃ * L) * (c₃ - c₂ * Real.exp ((c₃ - c₂) * L)) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hmul)
    have hid : Real.exp (-c₃ * L) * (c₃ - c₂ * Real.exp ((c₃ - c₂) * L)) =
        -c₂ * Real.exp (-c₂ * L) + c₃ * Real.exp (-c₃ * L) := by
      rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (-c₃ * L)) c₂, mul_assoc, ← Real.exp_add]
      have harg : -c₃ * L + (c₃ - c₂) * L = -c₂ * L := by ring
      rw [harg]
      ring
    linarith
  have hmono : StrictMonoOn f (Set.Ioc 0 Lm) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 Lm) hf_cont.continuousOn ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact hderiv_pos x hx.2
  have hanti : StrictAntiOn f (Set.Ici Lm) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici Lm) hf_cont.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    exact hderiv_neg x hx
  have htend : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.exp (-c₂ * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂_pos) tendsto_id)
    have h2 : Tendsto (fun L : ℝ => Real.exp (-c₃ * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₃_pos) tendsto_id)
    simpa [f] using h1.sub h2
  have hle_Lm : ∀ L : Set.Ioi (0 : ℝ), f L ≤ f Lm := by
    intro L
    rcases le_total (L : ℝ) Lm with h | h
    · exact hmono.monotoneOn ⟨L.2, h⟩ ⟨hLm_pos, le_rfl⟩ h
    · exact hanti.antitoneOn (Set.mem_Ici.mpr le_rfl) h h
  have hsup : deltaHm T φ = deltaH T Lm φ := by
    rw [deltaHm, hdelta_exp Lm]
    have hfun : (fun L : Set.Ioi (0 : ℝ) => deltaH T L φ) = fun L : Set.Ioi (0 : ℝ) => f L := by
      ext L; exact hdelta_exp L
    rw [hfun]
    refine le_antisymm (ciSup_le hle_Lm) ?_
    have hbdd : BddAbove (Set.range (fun L : Set.Ioi (0 : ℝ) => f L)) := by
      refine ⟨f Lm, ?_⟩
      rintro _ ⟨L, rfl⟩
      exact hle_Lm L
    exact le_ciSup hbdd ⟨Lm, hLm_pos⟩
  refine ⟨Lm, hLm_pos, ?_, ?_, ?_, hsup⟩
  · rwa [hf_eq]
  · rwa [hf_eq]
  · rwa [hf_eq]
