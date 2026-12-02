-- Prove2me | solution 1 for UnitaryProducts.Paper.regulated_evolution_rounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:17.489583+00:00
-- url     : https://prove2.me/submissions/bc6f484e-2cb2-4b90-a28d-789aab3995a6

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_b8.hex_01.Thm_UnitaryProducts_Paper_rounded_clock_piecewise_endpoint
public import Theorems.hex_73.hex_84.Thm_UnitaryProducts_Paper_rounded_clock_product_split
public import Theorems.hex_29.hex_c0.Thm_UnitaryProducts_Paper_rounded_clock_product_eq_unitProduct
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution

section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem rounded_clock_endpoint (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N)
    (V : ℝ → 𝕄) (hV : IsEvolution (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) V 0 T) :
    V T = UnitaryProducts.evol (H 1) (T/(2*N)) * (unitProduct (fun s ↦ (T/N) • H s) N).1 *
      UnitaryProducts.evol (H 0) (-(T/(2*N))) :=
  (rounded_clock_piecewise_endpoint H hH T N hT hN V hV).trans
    ((rounded_clock_product_split H T N hN).trans (rounded_clock_product_eq_unitProduct H T N))
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution :
    (∀ (H : ℝ → 𝕄) (T : ℝ), 0 < T → (∀ t ∈ Icc 0 T, (H t).IsHermitian) →
      IsRegulated H 0 T →
      ∃ U : ℝ → 𝕄, IsEvolution H U 0 T ∧
        (∀ V : ℝ → 𝕄, IsEvolution H V 0 T → EqOn V U (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, ContinuousWithinAt H (Icc 0 T) t →
          HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t) ∧
        ∀ (τ : ℕ → ℝ) (A : ℕ → 𝕄) (n : ℕ), (∀ j, 0 < τ j) → UnitaryProducts.switchTime τ n = T →
          (∀ j < n, ∀ s ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
            H s = A j) →
          U T = UnitaryProducts.pieceProduct τ A n) ∧
    (∀ (H : ℝ → 𝕄), (∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) →
      ∀ (T : ℝ) (N : ℕ), 0 < T → 1 ≤ N →
      ∀ V : ℝ → 𝕄, IsEvolution (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) V 0 T →
        V T = UnitaryProducts.evol (H 1) (T/(2*N)) * (unitProduct (fun s ↦ (T/N) • H s) N).1 *
          UnitaryProducts.evol (H 0) (-(T/(2*N)))) :=
  ⟨fun _ _ ↦ regulated_evolution, rounded_clock_endpoint⟩
end UnitaryProducts.Paper
