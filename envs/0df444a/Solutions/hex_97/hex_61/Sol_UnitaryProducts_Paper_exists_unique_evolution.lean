-- Prove2me | solution 1 for UnitaryProducts.Paper.exists_unique_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:16.601606+00:00
-- url     : https://prove2.me/submissions/786eab39-d38d-4b24-af0e-2cb2622d72c9

module
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Theorems.hex_85.hex_0d.Thm_UnitaryProducts_Paper_regulated_evolution_rounded


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator ENNReal
open Complex Set MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (T : ℝ) (hT : 0 < T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) (hreg : IsRegulated H 0 T) :
    ∃ U : ℝ → 𝕄, IsEvolution H U 0 T ∧
      ∀ V : ℝ → 𝕄, IsEvolution H V 0 T → EqOn V U (Icc 0 T) :=
  ((regulated_evolution_rounded (d := d)).1 H T hT hH hreg).imp fun _ h ↦ ⟨h.1, h.2.1⟩
end UnitaryProducts.Paper
