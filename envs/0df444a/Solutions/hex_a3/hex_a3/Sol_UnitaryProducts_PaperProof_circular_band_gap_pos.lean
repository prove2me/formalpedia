-- Prove2me | solution 1 for UnitaryProducts.PaperProof.circular_band_gap_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:56.962034+00:00
-- url     : https://prove2.me/submissions/0a0d0ffa-ce12-40a6-a8e7-72d5a31128ce

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) {s : ℝ} (hs : s ∈ K) :
    0 < circularGap (W s) (α s) (β s) := by
  let S := {x : ℝ | x ∈ Ioo (α s) (α s + 2 * π) ∧
    Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ (W s)}
  have hfinite : S.Finite := by
    apply Set.Finite.of_finite_image (f := fun x : ℝ ↦ Complex.exp (-I * (x : ℂ)))
    · exact (Matrix.finite_spectrum (W s)).subset (by rintro z ⟨x, hx, rfl⟩; exact hx.2)
    · intro x hx y hy heq
      exact phase_inj hx.1 hy.1 heq
  let D := {g : ℝ | ∃ x y : ℝ, x ∈ Ioo (α s) (β s) ∧
    y ∈ Ioo (β s) (α s + 2 * π) ∧
    Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ (W s) ∧
    Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ (W s) ∧
    g = min (y - x) (2 * π - (y - x))}
  have hDfinite : D.Finite := by
    apply ((hfinite.prod hfinite).image
      (fun p : ℝ × ℝ ↦ min (p.2 - p.1) (2 * π - (p.2 - p.1)))).subset
    rintro g ⟨x, y, hx, hy, hxs, hys, rfl⟩
    exact ⟨(x, y), ⟨⟨⟨hx.1, hx.2.trans (hband.2.2 s hs).2.1⟩, hxs⟩,
      ⟨⟨(hband.2.2 s hs).1.trans hy.1, hy.2⟩, hys⟩⟩, rfl⟩
  have hDne : D.Nonempty := by
    obtain ⟨x, hx, hxs⟩ := (hband.2.2 s hs).2.2.2.2.1
    obtain ⟨y, hy, hys⟩ := (hband.2.2 s hs).2.2.2.2.2
    exact ⟨_, x, y, hx, hy, hxs, hys, rfl⟩
  obtain ⟨x, y, hx, hy, _, _, heq⟩ := hDne.csInf_mem hDfinite
  change 0 < sInf D
  rw [heq]
  exact lt_min (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])
end UnitaryProducts.PaperProof
