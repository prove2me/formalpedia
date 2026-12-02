-- Prove2me | solution 1 for UnitaryProducts.Paper.roundedEvolution_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:47.356647+00:00
-- url     : https://prove2.me/submissions/4f7d7217-867b-48d8-90ea-c56ca4159ecf

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_6a.hex_9a.Thm_UnitaryProducts_Paper_generatedEvolution_eqOn
public import Theorems.hex_c6.hex_8a.Thm_UnitaryProducts_Paper_roundedEvolution_regulated
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem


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
theorem _root_.solution {H V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) :
    EqOn V (roundedEvolution H T) (Icc 0 T) := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  exact generatedEvolution_eqOn ht
    (fun t ht' ↦ hH _ (sample_mem (N := T)
      ⟨div_nonneg ht'.1 ht.le, (div_le_one ht).mpr ht'.2⟩))
    (roundedEvolution_regulated H hT) hV
end UnitaryProducts.Paper
