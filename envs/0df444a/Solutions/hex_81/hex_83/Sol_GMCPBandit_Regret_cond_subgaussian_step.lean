-- Prove2me | solution 1 for GMCPBandit.Regret.cond_subgaussian_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:30:24.243933+00:00
-- url     : https://prove2.me/submissions/6cef1e5b-6d33-4d72-9d90-f982d05f5650

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma cs_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

private lemma cs_lintegral_g {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax)
    (η : ℝ) : ∫⁻ r, ENNReal.ofReal (g r η) ∂ν = 1 := by
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  rw [← ofReal_integral_eq_lintegral_ofReal (hglm.integrable η)
    (hae.mono fun r hr => (hglm.pos r hr η).le), hglm.normalized η, ENNReal.ofReal_one]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax)
    (βk : Fin d → ℝ) (H : Ω → β) (X : Ω → Fin d → ℝ) (Rk : Ω → ℝ)
    (hH : Measurable H) (hX : Measurable X) (hR : Measurable Rk)
    (hind : IndepFun H (fun ω => (X ω, Rk ω)) P)
    (hlaw : ∀ S : Set (Fin d → ℝ), ∀ B : Set ℝ, MeasurableSet S → MeasurableSet B →
      P {ω | X ω ∈ S ∧ Rk ω ∈ B} = ∫⁻ x in S, ∫⁻ r in B, ENNReal.ofReal (g r (x ⬝ᵥ βk)) ∂ν ∂PX)
    (h𝒳 : MeasurableSet 𝒳) (hX𝒳 : ∀ ω, X ω ∈ 𝒳)
    (φ : β → ℝ) (hφ : Measurable φ) (E : Set (β × (Fin d → ℝ))) (hE : MeasurableSet E)
    (ψ : (Fin d → ℝ) → ℝ → ℝ) (hψ : Measurable (Function.uncurry ψ)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x ∈ 𝒳, ∫⁻ r, ENNReal.ofReal (Real.exp (ψ x r)) * ENNReal.ofReal (g r (x ⬝ᵥ βk)) ∂ν ≤
      ENNReal.ofReal (Real.exp c)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω) +
        E.indicator (fun _ => (1 : ℝ)) (H ω, X ω) * ψ (X ω) (Rk ω))) ∂P ≤
      ENNReal.ofReal (Real.exp c) * ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω))) ∂P := by
  classical
  have := cs_sfinite hglm
  set f : (Fin d → ℝ) → ℝ → ENNReal := fun x r => ENNReal.ofReal (g r (x ⬝ᵥ βk)) with hfdef
  have hgm : Measurable (fun p : (Fin d → ℝ) × ℝ => g p.2 (p.1 ⬝ᵥ βk)) :=
    hglm.measurable_g.comp
      (measurable_snd.prodMk ((continuous_fst.dotProduct (continuous_const (y := βk))).measurable))
  have hfm : Measurable (Function.uncurry f) := ENNReal.measurable_ofReal.comp hgm
  set κ : Kernel (Fin d → ℝ) ℝ := (Kernel.const (Fin d → ℝ) ν).withDensity f with hκ
  have hκs : IsSFiniteKernel κ :=
    ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have hκapp : ∀ x, κ x = ν.withDensity (f x) := by
    intro x; rw [hκ, Kernel.withDensity_apply _ hfm, Kernel.const_apply]
  set Y : Ω → (Fin d → ℝ) × ℝ := fun ω => (X ω, Rk ω) with hY
  have hYm : Measurable Y := hX.prodMk hR
  -- PX is a probability measure, concentrated on 𝒳
  have hPXS : ∀ S, MeasurableSet S → PX S = P {ω | X ω ∈ S} := by
    intro S hS
    have := hlaw S Set.univ hS MeasurableSet.univ
    simp only [Set.mem_univ, and_true, Measure.restrict_univ] at this
    rw [this]
    rw [show PX S = ∫⁻ x in S, 1 ∂PX by simp]
    refine setLIntegral_congr_fun hS (fun x _ => ?_)
    exact (cs_lintegral_g hglm _).symm
  have hPXfin : IsFiniteMeasure PX := ⟨by
    rw [hPXS _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hPX𝒳 : ∀ᵐ x ∂PX, x ∈ 𝒳 := by
    rw [ae_iff]
    have : {a | a ∉ 𝒳} = 𝒳ᶜ := rfl
    rw [this, hPXS _ h𝒳.compl]
    have : {ω | X ω ∈ 𝒳ᶜ} = ∅ := by ext ω; simp [hX𝒳 ω]
    rw [this, measure_empty]
  -- law of Y
  have hrect : ∀ s ∈ Set.image2 (· ×ˢ ·) {s : Set (Fin d → ℝ) | MeasurableSet s}
      {u : Set ℝ | MeasurableSet u}, P.map Y s = (PX ⊗ₘ κ) s := by
    rintro _ ⟨s, hs, u, hu, rfl⟩
    have hs : MeasurableSet s := hs
    have hu : MeasurableSet u := hu
    rw [Measure.map_apply hYm (hs.prod hu), Measure.compProd_apply_prod hs hu]
    have : Y ⁻¹' (s ×ˢ u) = {ω | X ω ∈ s ∧ Rk ω ∈ u} := by ext ω; simp [hY]
    rw [this, hlaw s u hs hu]
    refine setLIntegral_congr_fun hs (fun x _ => ?_)
    rw [hκapp, withDensity_apply _ hu]
  have hlawY : P.map Y = PX ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod hrect ?_
    have := hrect (Set.univ ×ˢ Set.univ) ⟨_, (MeasurableSet.univ : MeasurableSet
      (Set.univ : Set (Fin d → ℝ))), _, (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)), rfl⟩
    simpa using this
  -- the integrand as a function of (H, Y)
  set G : β × ((Fin d → ℝ) × ℝ) → ENNReal := fun p => ENNReal.ofReal (Real.exp (φ p.1 +
      E.indicator (fun _ => (1 : ℝ)) (p.1, p.2.1) * ψ p.2.1 p.2.2)) with hG
  have hGm : Measurable G := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (hφ.comp measurable_fst).add (Measurable.mul ?_ ?_)
    · exact (measurable_const.indicator hE).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact hψ.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have hmapHY : P.map (fun ω => (H ω, Y ω)) = (P.map H).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hYm.aemeasurable).mp hind
  have hYfin : IsFiniteMeasure (P.map Y) := inferInstance
  have hLHS : ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω) +
        E.indicator (fun _ => (1 : ℝ)) (H ω, X ω) * ψ (X ω) (Rk ω))) ∂P =
      ∫⁻ h, ∫⁻ y, G (h, y) ∂(P.map Y) ∂(P.map H) := by
    rw [← lintegral_prod _ hGm.aemeasurable, ← hmapHY, lintegral_map hGm (hH.prodMk hYm)]
  -- inner bound
  have hinner : ∀ h, ∫⁻ y, G (h, y) ∂(P.map Y) ≤
      ENNReal.ofReal (Real.exp (φ h)) * ENNReal.ofReal (Real.exp c) := by
    intro h
    have hsplit : ∀ y, G (h, y) = ENNReal.ofReal (Real.exp (φ h)) *
        ENNReal.ofReal (Real.exp (E.indicator (fun _ => (1 : ℝ)) (h, y.1) * ψ y.1 y.2)) := by
      intro y
      simp only [hG]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hsplit]
    have hm2 : Measurable (fun y : (Fin d → ℝ) × ℝ =>
        ENNReal.ofReal (Real.exp (E.indicator (fun _ => (1 : ℝ)) (h, y.1) * ψ y.1 y.2))) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.mul ?_ hψ))
      exact (measurable_const.indicator hE).comp (measurable_const.prodMk measurable_fst)
    rw [lintegral_const_mul _ hm2]
    refine mul_le_mul_right ?_ _
    rw [hlawY, Measure.lintegral_compProd hm2]
    calc ∫⁻ x, ∫⁻ r, ENNReal.ofReal (Real.exp (E.indicator (fun _ => (1 : ℝ)) (h, x) * ψ x r)) ∂κ x ∂PX
        ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp c) ∂PX := by
          refine lintegral_mono_ae (hPX𝒳.mono fun x hx => ?_)
          have hfx : Measurable (f x) := hfm.comp (measurable_const.prodMk measurable_id)
          rw [hκapp, lintegral_withDensity_eq_lintegral_mul _ hfx (by
            exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul (hψ.comp (measurable_const.prodMk measurable_id)))))]
          by_cases hE' : (h, x) ∈ E
          · simp only [Set.indicator_of_mem hE', one_mul]
            refine le_trans (le_of_eq ?_) (hc x hx)
            refine lintegral_congr fun r => ?_
            simp only [Pi.mul_apply, hfdef]; rw [mul_comm]
          · simp only [Set.indicator_of_notMem hE', zero_mul, Real.exp_zero, ENNReal.ofReal_one,
              Pi.mul_apply, mul_one]
            rw [show ∫⁻ r, f x r ∂ν = 1 from cs_lintegral_g hglm _, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hc0)
      _ = ENNReal.ofReal (Real.exp c) := by
          rw [lintegral_const]
          have : PX Set.univ = 1 := by
            rw [hPXS _ MeasurableSet.univ]; simp
          rw [this, mul_one]
  rw [hLHS]
  calc ∫⁻ h, ∫⁻ y, G (h, y) ∂(P.map Y) ∂(P.map H)
      ≤ ∫⁻ h, ENNReal.ofReal (Real.exp (φ h)) * ENNReal.ofReal (Real.exp c) ∂(P.map H) :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (Real.exp c) * ∫⁻ ω, ENNReal.ofReal (Real.exp (φ (H ω))) ∂P := by
        have hm : Measurable (fun h => ENNReal.ofReal (Real.exp (φ h))) :=
          ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hφ)
        rw [lintegral_mul_const _ hm, lintegral_map hm hH, mul_comm]

