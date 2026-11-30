-- Prove2me | solution 1 for sq_diff_condExpExceptCoord_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:29.933138+00:00
-- url     : https://prove2.me/submissions/6e6309f4-41fd-4c10-aafb-6879adf2d36e

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_9f.hex_df.Thm_condExpExceptCoord_comm_ae
import Theorems.hex_55.hex_91.Thm_jensen_sq_condExpExceptCoord
import Theorems.hex_e5.hex_63.Thm_memLp_condExpExceptCoord

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution [NeZero n] {j : Fin n} (h0j : (0 : Fin n) ≠ j)
    (f : (Fin n → Ω) → ℝ) (hf : MemLp f 2 μˢ) :
    ∫ x, (condExpExceptCoord (μs := μs) (0 : Fin n) f x -
          condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) (0 : Fin n) f) x)^2 ∂μˢ ≤
    ∫ x, (f x - condExpExceptCoord (μs := μs) j f x)^2 ∂μˢ := by
  -- Linearity: E^{(0)}f - E^{(0)}(E^{(j)}f) = E^{(0)}(f - E^{(j)}f) a.e.
  have hlin : (fun x => condExpExceptCoord (μs := μs) (0 : Fin n) f x -
               condExpExceptCoord (μs := μs) (0 : Fin n) (condExpExceptCoord (μs := μs) j f) x) =ᶠ[ae μˢ]
              (fun x => condExpExceptCoord (μs := μs) (0 : Fin n) (fun y => f y - condExpExceptCoord (μs := μs) j f y) x) := by
    -- First establish a.e. slice integrability
    have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 (0 : Fin n) p.2)
               (μˢ.prod (μs 0)) μˢ := by
      constructor
      · exact measurable_update' (a := (0 : Fin n))
      · have hh : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 (0 : Fin n) q.1) :=
          (measurable_update' (a := (0 : Fin n))).comp measurable_swap
        calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 (0 : Fin n) p.2) (μˢ.prod (μs 0))
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 (0 : Fin n) q.1)
              (Measure.map Prod.swap (μˢ.prod (μs 0))) := (Measure.map_map hh measurable_swap).symm
          _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 (0 : Fin n) q.1) ((μs 0).prod μˢ) := by
              rw [Measure.prod_swap]
          _ = μˢ := map_update_prod_pi (0 : Fin n)
    have hf_prod : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 (0 : Fin n) p.2)) (μˢ.prod (μs 0)) :=
      hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable |>.mpr (hf.integrable one_le_two)
    have hint_f : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x (0 : Fin n) y)) (μs 0) :=
      hf_prod.prod_right_ae
    have hcond_f := memLp_condExpExceptCoord j f hf
    have hcond_prod : Integrable (fun p : (Fin n → Ω) × Ω => condExpExceptCoord (μs := μs) j f (Function.update p.1 (0 : Fin n) p.2)) (μˢ.prod (μs 0)) :=
      hmp.integrable_comp (hcond_f.integrable one_le_two).aestronglyMeasurable |>.mpr (hcond_f.integrable one_le_two)
    have hint_cond : ∀ᵐ x ∂μˢ, Integrable (fun y => condExpExceptCoord (μs := μs) j f (Function.update x (0 : Fin n) y)) (μs 0) :=
      hcond_prod.prod_right_ae
    -- Now use filter_upwards with both ae integrability hypotheses
    filter_upwards [hint_f, hint_cond] with x hx_f hx_cond
    show ∫ y, f (Function.update x 0 y) ∂(μs 0) - ∫ y, condExpExceptCoord (μs := μs) j f (Function.update x 0 y) ∂(μs 0) =
         ∫ y, (f (Function.update x 0 y) - condExpExceptCoord (μs := μs) j f (Function.update x 0 y)) ∂(μs 0)
    exact (integral_sub hx_f hx_cond).symm
  -- Apply Jensen to g = f - E^{(j)}f
  let g := fun y => f y - condExpExceptCoord (μs := μs) j f y
  have hg : MemLp g 2 μˢ := hf.sub (memLp_condExpExceptCoord j f hf)
  have hg_int := hg.integrable one_le_two
  have hg2 := hg.integrable_sq
  have hjensenG := jensen_sq_condExpExceptCoord (0 : Fin n) g hg_int hg2
  -- Need to connect the LHS with condExp of g
  have hae_eq : (fun x => condExpExceptCoord (μs := μs) (0 : Fin n) f x -
                 condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) (0 : Fin n) f) x) =ᶠ[ae μˢ]
                (fun x => condExpExceptCoord (μs := μs) (0 : Fin n) g x) := by
    have hcomm' := condExpExceptCoord_comm_ae h0j f (hf.integrable one_le_two)
    filter_upwards [hcomm', hlin] with x hx1 hx2
    rw [← hx1, hx2]
  calc ∫ x, (condExpExceptCoord (μs := μs) (0 : Fin n) f x -
             condExpExceptCoord (μs := μs) j (condExpExceptCoord (μs := μs) (0 : Fin n) f) x)^2 ∂μˢ
    _ = ∫ x, (condExpExceptCoord (μs := μs) (0 : Fin n) g x)^2 ∂μˢ := by
        apply integral_congr_ae
        filter_upwards [hae_eq] with x hx
        rw [hx]
    _ ≤ ∫ x, (g x)^2 ∂μˢ := hjensenG
    _ = ∫ x, (f x - condExpExceptCoord (μs := μs) j f x)^2 ∂μˢ := rfl
