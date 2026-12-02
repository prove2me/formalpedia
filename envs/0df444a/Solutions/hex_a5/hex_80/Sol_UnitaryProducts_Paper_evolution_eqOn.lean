-- Prove2me | solution 1 for UnitaryProducts.Paper.evolution_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:01.581156+00:00
-- url     : https://prove2.me/submissions/c4403dfa-baff-4ca6-8acb-4e91b402a46f

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_6a.hex_9a.Thm_UnitaryProducts_Paper_generatedEvolution_eqOn
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale


set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) (hr : IsRegulated H 0 1)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    EqOn U (evolution H T) (Icc 0 T) :=
  generatedEvolution_eqOn hT
    (fun _ ht ↦ hH _ ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩)
    (regulated_rescale hT hr) hU
end UnitaryProducts.Paper
