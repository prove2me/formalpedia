-- Prove2me | solution 1 for UnitaryProducts.Paper.roundedEvolution_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:49.49383+00:00
-- url     : https://prove2.me/submissions/d57b419e-21b5-4222-8e62-ed3110652f6b

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_a4.hex_fc.Thm_UnitaryProducts_Paper_generatedEvolution_spec
public import Theorems.hex_c6.hex_8a.Thm_UnitaryProducts_Paper_roundedEvolution_regulated
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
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
theorem _root_.solution {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) :
    IsEvolution (fun t ↦ H (sample T (t / T))) (roundedEvolution H T) 0 T := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨V, hV, _⟩ := regulated_evolution ht
    (fun t ht' ↦ hH _ (sample_mem (N := T)
      ⟨div_nonneg ht'.1 ht.le, (div_le_one ht).mpr ht'.2⟩))
    (roundedEvolution_regulated H hT)
  exact generatedEvolution_spec ⟨V, hV⟩
end UnitaryProducts.Paper
