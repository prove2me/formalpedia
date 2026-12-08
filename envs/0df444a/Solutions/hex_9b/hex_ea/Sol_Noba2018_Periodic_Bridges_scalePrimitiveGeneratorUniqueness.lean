-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveGeneratorUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:39:55.211197+00:00
-- url     : https://prove2.me/submissions/60ee08b9-d344-4aa9-9f1e-8f6f00093ca0

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (V : ℝ → ℝ) (hV : IsScaleFunction L d V)
    (hC : ContinuousOn (discountedGenerator L d (Wbar V)) (Ioi 0))
    (hLap : ∀ θ > 0, d < L.ψ θ →
      IntegrableOn (fun x => Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) =
          (L.ψ θ-d)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*Wbar V x)) :
    ∀ x > 0, discountedGenerator L d (Wbar V) x = 1 := by
  let R := discountedGenerator L d (Wbar V)
  have hRoot := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL d hd
  refine continuousOn_Ioi_eq_of_laplace_eq_signed R (fun _ => 1) (phi L d) hC
    continuousOn_const ?_
  intro θ hθ
  have ht := hRoot.1.trans hθ
  have hψ := (hRoot.2.2 θ ht.le).1 hθ
  obtain ⟨hvI,hvE⟩ := hV.2.2.2.2 θ ht.le hψ
  obtain ⟨hi,hE⟩ := positive_laplace_interval_primitive_real V θ ht hvI
  obtain ⟨hcI,hcE⟩ := positive_laplace_constant_reference θ ht
  obtain ⟨hRI,hRE⟩ := hLap θ ht hψ
  refine ⟨?_,?_,?_⟩
  · simpa only [R,neg_mul] using hRI
  · simpa only [neg_mul,mul_one] using hcI
  · simp only [R,neg_mul,mul_one]
    rw [hRE,hcE]
    change (L.ψ θ-d)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*(∫ y in (0 : ℝ)..x, V y)) = 1/θ
    rw [hE,hvE]
    field_simp [ht.ne',(sub_pos.mpr hψ).ne'] <;> ring
