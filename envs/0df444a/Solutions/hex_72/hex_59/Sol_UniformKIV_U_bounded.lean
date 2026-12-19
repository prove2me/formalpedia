-- Prove2me | solution 1 for UniformKIV.U_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:57.112617+00:00
-- url     : https://prove2.me/submissions/df5365db-f900-4940-9160-5c46cbb43392

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace
open MeasureTheory UniformKIV

namespace UniformKIV.UB

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma norm_outer_le (x : F) (y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : F × E => outer p.1 p.2) := by
  unfold outer; fun_prop

end UniformKIV.UB

open UniformKIV.UB in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    AEStronglyMeasurable (U M μ lam) M.P ∧ ∃ a : ℝ, ∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ a := by
  obtain ⟨_, hψ, hϕ, hκx, hκz, hσ, hψb, hϕb, -, -, hres, -⟩ := hM
  set d := M.h0 - hml M μ lam with hd
  set Ti := TmlInv M μ lam
  set Ss := Sstar M
  set R := Rz M μ
  set S0 := S M
  set Sz0 := Sz M
  let Φ : Hz × Hx × ℝ → Hx := fun p =>
    Ti ((Ss ∘L R ∘L (outer p.1 p.2.1 - S0) +
        ContinuousLinearMap.adjoint (Ss ∘L R ∘L (outer p.1 p.2.1 - S0)) +
        Ss ∘L R ∘L (Sz0 - outer p.1 p.1) ∘L R ∘L S0) d) +
      Ti (Ss (R ((p.2.2 - ⟪M.h0, p.2.1⟫_ℝ) • p.1)))
  have hU : ∀ o, U M μ lam o = Φ (M.ϕ o.1, M.ψ o.2.1, o.2.2) := fun o => rfl
  have hout : Continuous (fun p : Hz × Hx × ℝ => outer p.1 p.2.1) :=
    continuous_outer.comp (continuous_fst.prodMk continuous_snd.fst)
  have hout2 : Continuous (fun p : Hz × Hx × ℝ => outer p.1 p.1) :=
    continuous_outer.comp (continuous_fst.prodMk continuous_fst)
  have hMi : Continuous (fun p : Hz × Hx × ℝ => Ss ∘L R ∘L (outer p.1 p.2.1 - S0)) :=
    continuous_const.clm_comp (continuous_const.clm_comp (hout.sub continuous_const))
  have hAdj : Continuous (fun p : Hz × Hx × ℝ =>
      ContinuousLinearMap.adjoint (Ss ∘L R ∘L (outer p.1 p.2.1 - S0))) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Hx) (F := Hx)).continuous.comp hMi
  have hNi : Continuous (fun p : Hz × Hx × ℝ => Ss ∘L R ∘L (Sz0 - outer p.1 p.1) ∘L R ∘L S0) :=
    continuous_const.clm_comp (continuous_const.clm_comp
      ((continuous_const.sub hout2).clm_comp continuous_const))
  have hΦ : Continuous Φ := by
    refine (continuous_const.clm_apply (((hMi.add hAdj).add hNi).clm_apply continuous_const)).add
      (continuous_const.clm_apply (continuous_const.clm_apply (continuous_const.clm_apply ?_)))
    exact (continuous_snd.snd.sub (continuous_const.inner continuous_snd.fst)).smul continuous_fst
  have hfeat : Measurable (fun o : 𝒵 × 𝒳 × ℝ => (M.ϕ o.1, M.ψ o.2.1, o.2.2)) :=
    (hϕ.comp measurable_fst).prodMk ((hψ.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  constructor
  · have : U M μ lam = Φ ∘ (fun o : 𝒵 × 𝒳 × ℝ => (M.ϕ o.1, M.ψ o.2.1, o.2.2)) := funext hU
    rw [this]
    exact (hΦ.measurable.comp hfeat).aestronglyMeasurable
  · set m1 := ‖Ss‖ * (‖R‖ * (κz * κx + ‖S0‖))
    set m2 := ‖Ss‖ * (‖R‖ * ((‖Sz0‖ + κz * κz) * (‖R‖ * ‖S0‖)))
    refine ⟨‖Ti‖ * ((m1 + m1 + m2) * ‖d‖) + ‖Ti‖ * (‖Ss‖ * (‖R‖ * (σbar * κz))), ?_⟩
    filter_upwards [hres] with o ho
    rw [hU]
    set a := M.ϕ o.1
    set c := M.ψ o.2.1
    have ha : ‖a‖ ≤ κz := hϕb _
    have hc : ‖c‖ ≤ κx := hψb _
    have hr : |o.2.2 - ⟪M.h0, c⟫_ℝ| ≤ σbar := ho
    have h1 : ‖Ss ∘L R ∘L (outer a c - S0)‖ ≤ m1 := by
      calc ‖Ss ∘L R ∘L (outer a c - S0)‖ ≤ ‖Ss‖ * ‖R ∘L (outer a c - S0)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Ss‖ * (‖R‖ * ‖outer a c - S0‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ m1 := by
            show _ ≤ ‖Ss‖ * (‖R‖ * (κz * κx + ‖S0‖))
            gcongr
            calc ‖outer a c - S0‖ ≤ ‖outer a c‖ + ‖S0‖ := norm_sub_le _ _
              _ ≤ κz * κx + ‖S0‖ := by
                  gcongr
                  exact (norm_outer_le _ _).trans (mul_le_mul ha hc (norm_nonneg _) hκz.le)
    have h2 : ‖ContinuousLinearMap.adjoint (Ss ∘L R ∘L (outer a c - S0))‖ ≤ m1 := by
      rw [LinearIsometryEquiv.norm_map]; exact h1
    have h3 : ‖Ss ∘L R ∘L (Sz0 - outer a a) ∘L R ∘L S0‖ ≤ m2 := by
      calc ‖Ss ∘L R ∘L (Sz0 - outer a a) ∘L R ∘L S0‖
          ≤ ‖Ss‖ * ‖R ∘L (Sz0 - outer a a) ∘L R ∘L S0‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖Ss‖ * (‖R‖ * ‖(Sz0 - outer a a) ∘L R ∘L S0‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖Ss‖ * (‖R‖ * (‖Sz0 - outer a a‖ * ‖R ∘L S0‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ m2 := by
            show _ ≤ ‖Ss‖ * (‖R‖ * ((‖Sz0‖ + κz * κz) * (‖R‖ * ‖S0‖)))
            gcongr
            · calc ‖Sz0 - outer a a‖ ≤ ‖Sz0‖ + ‖outer a a‖ := norm_sub_le _ _
                _ ≤ ‖Sz0‖ + κz * κz := by
                    gcongr
                    exact (norm_outer_le _ _).trans (mul_le_mul ha ha (norm_nonneg _) hκz.le)
            · exact ContinuousLinearMap.opNorm_comp_le _ _
    have hA : ‖(Ss ∘L R ∘L (outer a c - S0) +
        ContinuousLinearMap.adjoint (Ss ∘L R ∘L (outer a c - S0)) +
        Ss ∘L R ∘L (Sz0 - outer a a) ∘L R ∘L S0) d‖ ≤ (m1 + m1 + m2) * ‖d‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      gcongr
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hB : ‖Ss (R ((o.2.2 - ⟪M.h0, c⟫_ℝ) • a))‖ ≤ ‖Ss‖ * (‖R‖ * (σbar * κz)) := by
      calc ‖Ss (R ((o.2.2 - ⟪M.h0, c⟫_ℝ) • a))‖ ≤ ‖Ss‖ * ‖R ((o.2.2 - ⟪M.h0, c⟫_ℝ) • a)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖Ss‖ * (‖R‖ * ‖(o.2.2 - ⟪M.h0, c⟫_ℝ) • a‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖Ss‖ * (‖R‖ * (σbar * κz)) := by
            gcongr
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul hr ha (norm_nonneg _) hσ.le
    calc ‖Φ (a, c, o.2.2)‖ ≤ ‖Ti ((Ss ∘L R ∘L (outer a c - S0) +
          ContinuousLinearMap.adjoint (Ss ∘L R ∘L (outer a c - S0)) +
          Ss ∘L R ∘L (Sz0 - outer a a) ∘L R ∘L S0) d)‖ +
          ‖Ti (Ss (R ((o.2.2 - ⟪M.h0, c⟫_ℝ) • a)))‖ := norm_add_le _ _
      _ ≤ _ := by
          gcongr
          · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
          · exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
