-- Prove2me | solution 1 for UnitaryProducts.Paper.generatedEvolution_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:27:59.03475+00:00
-- url     : https://prove2.me/submissions/1316cf6d-fa2a-4df0-b3b1-d2706e5185ae

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_a4.hex_fc.Thm_UnitaryProducts_Paper_generatedEvolution_spec
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution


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
theorem _root_.solution {G U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hG : ∀ t ∈ Icc 0 T, (G t).IsHermitian) (hr : IsRegulated G 0 T)
    (hU : IsEvolution G U 0 T) : EqOn U (generatedEvolution G T) (Icc 0 T) := by
  obtain ⟨V, hV, huniq, _⟩ := regulated_evolution hT hG hr
  have he := generatedEvolution_spec ⟨V, hV⟩
  exact fun t ht ↦ (huniq U hU ht).trans (huniq _ he ht).symm
end UnitaryProducts.Paper
