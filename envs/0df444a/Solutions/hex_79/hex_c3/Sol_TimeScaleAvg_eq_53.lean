-- Prove2me | solution 1 for TimeScaleAvg.eq_53
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:07:37.335868+00:00
-- url     : https://prove2.me/submissions/6588178b-0dca-4d57-8d1b-57d0d4a6ff3b

import Definitions.hex_e6.hex_40.Def_TimeScaleAvg_AssumptionA
import Definitions.hex_bd.hex_7b.Def_TimeScaleAvg_muS
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open Filter Topology MeasureTheory
namespace TimeScaleAvg

/-- Eq. (53), Jensen's inequality for `μ_s` (Attouch, Boţ & Nguyen, arXiv:2208.08260v3, p.9). For
`y` continuous on `[s₀, s]`,
`f(∫_{s₀}^{s} y(u) dμ_s(u)) - inf_H f ≤ ∫_{s₀}^{s} (f(y(u)) - inf_H f) dμ_s(u)`.

**Formalization Note.** The page has the solution `y` of (32), inside the proof of clause (v) under
`α > 3`. The inequality is stated here for every `y` continuous on `[s₀, s]` and every `α > 1`.
Continuity makes both integrals integrals of integrable functions, since `μ_s` is a finite measure
carried by `[s₀, s]`. -/
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : AssumptionA f) {α s₀ s : ℝ} (hs₀ : 0 < s₀) (hα : 1 < α) (hs : s₀ ≤ s)
    {y : ℝ → H} (hy : ContinuousOn y (Set.Icc s₀ s)) :
    f (∫ u, y u ∂(muS α s₀ s)) - (⨅ z, f z) ≤ ∫ u, (f (y u) - ⨅ z, f z) ∂(muS α s₀ s) := by
  classical
  let I := Set.Icc s₀ s
  let μ₀ : Measure ℝ := volume.restrict I
  let a := s₀ ^ (α-1) / s ^ (α-1)
  let g (u : ℝ) := (α-1) * (u ^ (α-2) / s ^ (α-1))
  let μ := muS α s₀ s
  have hs' : 0 < s := hs₀.trans_le hs
  have hpow : 0 < s ^ (α-1) := Real.rpow_pos_of_pos hs' _
  have hg0 : 0 ≤ᵐ[μ₀] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with u hu
    have hu0 : 0 ≤ u := hs₀.le.trans hu.1
    exact mul_nonneg (sub_nonneg.mpr hα.le) (div_nonneg (Real.rpow_nonneg hu0 _) hpow.le)
  have hint0 : Integrable g μ₀ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    have hp : ContinuousOn (fun u : ℝ => u ^ (α-2)) I := by
      apply continuousOn_id.rpow_const
      intro u hu
      exact Or.inl (ne_of_gt (lt_of_lt_of_le hs₀ hu.1))
    exact (hp.div_const _).const_mul _
  have hI : (∫ u, g u ∂μ₀) = 1-a := by
    change (∫ u in Set.Icc s₀ s, g u) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    have hg (u : ℝ) : g u = ((α-1) / s ^ (α-1)) * u ^ (α-2) := by dsimp [g]; ring
    simp_rw [hg]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α-2))]
    rw [show α-2+1 = α-1 by ring]
    have hαne : α-1 ≠ 0 := by linarith
    dsimp [a]
    field_simp [hαne,hpow.ne'] <;> ring
  have hμ : μ Set.univ = 1 := by
    change (ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u))) Set.univ = 1
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 hg0]
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ ∫ u, g u ∂μ₀ := integral_nonneg_of_ae hg0
    rw [← ENNReal.ofReal_add ha hb, hI]
    have hh : a+(1-a)=1 := by ring
    rw [hh, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have hIm : MeasurableSet I := measurableSet_Icc
  have hout : μ₀ Iᶜ = 0 := by
    change (volume.restrict I) Iᶜ = 0
    rw [Measure.restrict_apply hIm.compl]
    simp
  have hdirac : (Measure.dirac s₀ : Measure ℝ) Iᶜ = 0 := by
    have hmem : s₀ ∈ I := ⟨le_rfl,hs⟩
    rw [Measure.dirac_apply' s₀ hIm.compl]
    exact Set.indicator_of_notMem (show s₀ ∉ Iᶜ from fun hn => hn hmem) _
  have hμout : μ Iᶜ = 0 := by
    change (ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u))) Iᶜ = 0
    rw [Measure.add_apply, Measure.smul_apply, hdirac, smul_zero, zero_add]
    exact withDensity_absolutelyContinuous _ _ hout
  have hR : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμout)
  have hyi : Integrable y μ := by
    rw [← hR]
    exact hy.integrableOn_compact isCompact_Icc
  have hfi : Integrable (fun u => f (y u)) μ := by
    rw [← hR]
    exact (hf.contDiff.continuous.comp_continuousOn hy).integrableOn_compact isCompact_Icc
  have hJ := hf.convex.map_integral_le hf.contDiff.continuous.continuousOn isClosed_univ
    (ae_of_all μ (fun _ => Set.mem_univ _)) hyi hfi
  change f (∫ u, y u ∂μ) - (⨅ z, f z) ≤ ∫ u, (f (y u) - ⨅ z, f z) ∂μ
  rw [integral_sub hfi (integrable_const _), integral_const]
  simpa using sub_le_sub_right hJ (⨅ z, f z)


end TimeScaleAvg
