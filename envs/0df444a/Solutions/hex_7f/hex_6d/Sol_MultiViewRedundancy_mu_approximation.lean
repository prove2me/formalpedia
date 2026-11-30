-- Prove2me | solution 1 for MultiViewRedundancy.mu_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:18:14.910964+00:00
-- url     : https://prove2.me/submissions/8a687029-749c-4e49-b972-8d72aa778c3f

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z × ℝ)) [IsProbabilityMeasure ρ] (hY : MemLp (fun t => t.2.2) 2 ρ) :
    ∫ t, (muFn ρ t.1 - regXZ ρ t.1 t.2.1) ^ 2 ∂ρ ≤ epsMu ρ := by
  classical
  let x : X × Z × ℝ → X := Prod.fst
  let z : X × Z × ℝ → Z := fun t => t.2.1
  let y : X × Z × ℝ → ℝ := fun t => t.2.2
  let p := fun t : X × Z × ℝ => (x t,z t)
  let mx := MeasurableSpace.comap x inferInstance
  let mp := MeasurableSpace.comap p inferInstance
  let : MeasurableSpace (X × Z × ℝ) := Prod.instMeasurableSpace
  let a := fun t => regX ρ (x t)
  let b := fun t => regZ ρ (z t)
  let c := fun t => regXZ ρ (x t) (z t)
  let u := fun t => muFn ρ (x t)
  have hx : Measurable x := measurable_fst
  have hz : Measurable z := measurable_fst.comp measurable_snd
  have hp : Measurable p := hx.prodMk hz
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hi : Integrable y ρ := hY.integrable h2
  have ha : ρ[y | mx] =ᵐ[ρ] a := by
    simpa [a,regX,condDistrib,x,y,mx] using condExp_ae_eq_integral_condDistrib' hx hi
  have hb : ρ[y | MeasurableSpace.comap z inferInstance] =ᵐ[ρ] b := by
    simpa [b,regZ,condDistrib,z,y] using condExp_ae_eq_integral_condDistrib' hz hi
  have hc : ρ[y | mp] =ᵐ[ρ] c := by
    simpa [c,regXZ,condDistrib,x,z,y,p,mp] using condExp_ae_eq_integral_condDistrib' hp hi
  have A := (hY.condExp (m := mx) h2).ae_eq ha
  have B := (hY.condExp (m := MeasurableSpace.comap z inferInstance) h2).ae_eq hb
  have C := (hY.condExp (m := mp) h2).ae_eq hc
  have hreg : StronglyMeasurable (regZ ρ) := stronglyMeasurable_id.integral_kernel
  have hu : ρ[b | mx] =ᵐ[ρ] u := by
    simpa [u,b,mx,x,z,muFn,condDistrib] using
      condExp_ae_eq_integral_condDistrib hx hz.aemeasurable hreg (B.integrable h2)
  have U := (B.condExp (m := mx) h2).ae_eq hu
  have hle : mx ≤ mp := by
    change MeasurableSpace.comap (Prod.fst ∘ p) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have ht : ρ[c | mx] =ᵐ[ρ] a :=
    (condExp_congr_ae hc.symm).trans ((condExp_condExp_of_le hle hp.comap_le).trans ha)
  have he : ρ[b-c | mx] =ᵐ[ρ] u-a :=
    (condExp_sub (B.integrable h2) (C.integrable h2) mx).trans (hu.sub ht)
  have hcon := (B.sub C).lpNorm_condExp_le_lpNorm (m := mx) h2
  rw [← toReal_eLpNorm integrable_condExp.1, eLpNorm_congr_ae he,
    toReal_eLpNorm (U.sub A).1] at hcon
  have htri := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h := c) U A h2
  have hs (f : X × Z × ℝ → ℝ) (hf : MemLp f 2 ρ) :
      lpNorm f 2 ρ = Real.sqrt (∫ t, f t ^ 2 ∂ρ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.1,Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs, sq_abs, one_div]
  have hh := htri.trans (add_le_add hcon le_rfl)
  rw [hs _ (U.sub C), hs _ (B.sub C), hs _ (A.sub C)] at hh
  change Real.sqrt (∫ t, (muFn ρ t.1 - regXZ ρ t.1 t.2.1)^2 ∂ρ) ≤
    Real.sqrt (epsZ ρ) + Real.sqrt (epsX ρ) at hh
  have hX : 0 ≤ epsX ρ := integral_nonneg fun _ => sq_nonneg _
  have hZ : 0 ≤ epsZ ρ := integral_nonneg fun _ => sq_nonneg _
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (epsZ ρ), Real.sqrt_nonneg (epsX ρ), Real.sqrt_nonneg (∫ t, (muFn ρ t.1 - regXZ ρ t.1 t.2.1)^2 ∂ρ)]) hh
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  unfold epsMu
  rw [Real.sqrt_mul hX]
  nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hZ]

end MultiViewRedundancy
