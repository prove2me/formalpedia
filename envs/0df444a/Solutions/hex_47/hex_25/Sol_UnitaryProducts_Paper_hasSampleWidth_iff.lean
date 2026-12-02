-- Prove2me | solution 1 for UnitaryProducts.Paper.hasSampleWidth_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:19:52.280289+00:00
-- url     : https://prove2.me/submissions/13c026f3-8a99-4bd4-bf3a-bf5d9b32ba2d

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample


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
theorem _root_.solution {H : ℝ → 𝕄} (hH : IsTimeDepHamiltonian H)
    {T : ℕ} {w : ℝ} : HasSampleWidth H T w ↔
      ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hj)).eigenvalues p -
          (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w := by
  constructor
  · intro h j hj
    exact (hasSpectralWidth_iff (hH _ (walkCubic_sample hj))).1 (h j hj)
  · intro h j hj
    exact (hasSpectralWidth_iff (hH _ (walkCubic_sample hj))).2 (h j hj)
end UnitaryProducts.Paper
