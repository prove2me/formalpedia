-- Prove2me | solution 1 for DirichletBridge.variationalEigenvalue_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:46.091912+00:00
-- url     : https://prove2.me/submissions/0ecab25d-cbe8-4c07-895c-244257abf927

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top
public import Theorems.hex_65.hex_c6.Thm_dirichletEigenvalue_mono


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution {Ω : Set ℂ} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) : Monotone (variationalEigenvalue Ω) := by
  intro i j hij
  exact ENNReal.toReal_mono (dirichletEigenvalue_lt_top hopen hne j).ne
    (dirichletEigenvalue_mono Ω hij)
end DirichletBridge
