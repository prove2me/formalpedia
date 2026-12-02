-- Prove2me | solution 1 for UnitaryProducts.Paper.hasWidth_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:20:32.129161+00:00
-- url     : https://prove2.me/submissions/17da117b-7584-476f-8e19-09f20b4190a9

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_3f.hex_0d.Thm_UnitaryProducts_Paper_hasSpectralWidth_iff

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
theorem _root_.solution {H : ℝ → 𝕄} (hH : IsTimeDepHamiltonian H) {w : ℝ} :
    HasWidth H w ↔ ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w := by
  constructor
  · intro h s hs
    exact (hasSpectralWidth_iff (hH s hs)).1 (h s hs)
  · intro h s hs
    exact (hasSpectralWidth_iff (hH s hs)).2 (h s hs)
end UnitaryProducts.Paper
