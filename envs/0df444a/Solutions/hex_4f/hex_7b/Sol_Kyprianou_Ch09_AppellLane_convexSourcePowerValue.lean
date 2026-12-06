-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.convexSourcePowerValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:18.192477+00:00
-- url     : https://prove2.me/submissions/e8e7c4a8-5ead-4751-a796-31ffed41e6e2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.Analysis.Convex.Mul

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal

private theorem privateConvexStoppingEnvelope {Ω I : Type*} [MeasurableSpace Ω] [Nonempty I]
    (P : Measure Ω) (G : I → Ω → ℝ → ℝ)
    (hg : ∀ i, ∀ᵐ w ∂P, ConvexOn ℝ univ (G i w))
    (hint : ∀ i x, Integrable (fun w => G i w x) P)
    (hfin : ∀ x : ℝ, BddAbove (range fun i => ∫ w, G i w x ∂P)) :
    let v := fun x : ℝ => sSup (range fun i => ∫ w, G i w x ∂P)
    ConvexOn ℝ univ v ∧ Continuous v ∧
      ∀ z : ℝ, DifferentiableWithinAt ℝ v (Iic z) z ∧
        DifferentiableWithinAt ℝ v (Ici z) z := by
  let v := fun x : ℝ => sSup (range fun i => ∫ w, G i w x ∂P)
  have hc : ConvexOn ℝ univ v := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i, rfl⟩
    have hintx := hint i x
    have hinty := hint i y
    have hh : ∀ᵐ w ∂P, G i w (a • x + b • y) ≤
        a * G i w x + b * G i w y :=
      (hg i).mono fun w hw => by simpa only [smul_eq_mul] using hw.2 hx hy ha hb hab
    calc
      _ ≤ ∫ w, a * G i w x + b * G i w y ∂P :=
        integral_mono_ae (hint _ _) ((hintx.const_mul a).add (hinty.const_mul b)) hh
      _ = a * (∫ w, G i w x ∂P) + b * (∫ w, G i w y ∂P) := by
        rw [integral_add (hintx.const_mul a) (hinty.const_mul b), integral_const_mul,
          integral_const_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup (hfin x) ⟨i, rfl⟩) ha)
        (mul_le_mul_of_nonneg_left (le_csSup (hfin y) ⟨i, rfl⟩) hb)
  refine ⟨hc, continuousOn_univ.mp (hc.continuousOn isOpen_univ), ?_⟩
  intro z
  have hz : z ∈ interior (univ : Set ℝ) := by simp
  exact ⟨(hc.hasDerivWithinAt_sSup_slope_of_mem_interior hz).Iic_of_Iio.differentiableWithinAt,
    (hc.hasDerivWithinAt_sInf_slope_of_mem_interior hz).Ici_of_Ioi.differentiableWithinAt⟩

/-- The true stopping value is convex and continuous whenever the true
stopped power rewards are integrable and have a finite upper bound. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (n : ℕ)
    (hNonempty : ∃ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ)
    (B : ℝ → ℝ)
    (hUpper : ∀ x : ℝ, ∀ τ, AdmissibleStop F τ →
      Integrable (stoppedGain X (powerGain n) q x (fun _ => 0) τ) P ∧
      (∫ w, stoppedGain X (powerGain n) q x (fun _ => 0) τ w ∂P) ≤ B x) :
    let v := fun x => optionValue P F X (powerGain n) q x (fun _ => 0)
    ConvexOn ℝ univ v ∧ Continuous v := by
  intro v
  let I := {τ : Ω → WithTop ℝ≥0 // AdmissibleStop F τ}
  haveI : Nonempty I := by
    obtain ⟨τ,hτ⟩ := hNonempty
    exact ⟨⟨τ,hτ⟩⟩
  let G := fun (τ : I) w x => stoppedGain X (powerGain n) q x (fun _ => 0) τ.1 w
  have hConv (τ : I) : ∀ᵐ w ∂P, ConvexOn ℝ univ (G τ w) := by
    refine Eventually.of_forall ?_
    intro w
    dsimp only [G, stoppedGain]
    induction τ.1 w using WithTop.recTopCoe with
    | top => exact convexOn_const 0 convex_univ
    | coe t =>
      let y := X t w
      have hAff : ConvexOn ℝ univ (fun x : ℝ => x + y) :=
        (convexOn_id convex_univ).add_const y
      have hMax : ConvexOn ℝ univ (fun x : ℝ => max (x + y) 0) :=
        hAff.sup (convexOn_const 0 convex_univ)
      have hPow : ConvexOn ℝ univ (fun x : ℝ => max (x+y) 0 ^ n) :=
        hMax.pow (fun x _ => le_max_right (x+y) 0) n
      exact hPow.smul (Real.exp_nonneg _)
  have hInt (τ : I) (x : ℝ) : Integrable (fun w => G τ w x) P :=
    (hUpper x τ.1 τ.2).1
  have hBound (x : ℝ) : BddAbove (range fun (τ : I) => ∫ w, G τ w x ∂P) := by
    refine ⟨B x,?_⟩
    rintro _ ⟨τ,rfl⟩
    exact (hUpper x τ.1 τ.2).2
  have hv : v = fun x : ℝ => sSup (range fun (τ : I) => ∫ w, G τ w x ∂P) := by
    funext x
    unfold v optionValue
    congr 1
    ext y
    constructor
    · rintro ⟨τ,hτ,rfl⟩
      exact ⟨⟨τ,hτ⟩,rfl⟩
    · rintro ⟨τ,rfl⟩
      exact ⟨τ.1,τ.2,rfl⟩
  rw [hv]
  exact ⟨(privateConvexStoppingEnvelope P G hConv hInt hBound).1,
    (privateConvexStoppingEnvelope P G hConv hInt hBound).2.1⟩
