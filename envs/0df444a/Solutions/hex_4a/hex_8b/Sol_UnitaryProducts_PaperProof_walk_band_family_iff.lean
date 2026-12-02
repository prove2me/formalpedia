-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_band_family_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:45.753988+00:00
-- url     : https://prove2.me/submissions/e1eda715-df5a-4824-984f-29b3eb87daaa

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Theorems.hex_13.hex_05.Thm_UnitaryProducts_Paper_norm_of_mem_spectrum
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_24.hex_31.Thm_UnitaryProducts_Paper_phase_of_unit


set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hu : (walk W 1).1)
    (horder : ∀ s ∈ Icc (0 : ℝ) 1, α s < β s ∧ β s < α s + 2 * π) :
    circularBand W α β ↔ spectralWindowFamily true W α β := by
  constructor
  · intro hband
    refine ⟨hband.1, hband.2.1, ?_⟩
    intro s hs
    have hb := hband.2.2 s hs
    refine ⟨hu s hs, ?_, ?_, hb.2.2.1, hb.2.2.2.1⟩
    · obtain ⟨x, hx, hxs⟩ := hb.2.2.2.2.1
      exact ⟨_, hxs, x, hx, rfl⟩
    · obtain ⟨y, hy, hys⟩ := hb.2.2.2.2.2
      refine ⟨_, hys, ?_⟩
      rintro ⟨x, hx, he⟩
      have hxy := phase_inj ⟨hx.1, hx.2.trans hb.2.1⟩
        ⟨hb.1.trans hy.1, hy.2⟩ he
      linarith [hx.2, hy.1]
  · intro hfamily
    refine ⟨hfamily.1, hfamily.2.1, ?_⟩
    intro s hs
    have hb := hfamily.2.2 s hs
    have ho := horder s hs
    refine ⟨ho.1, ho.2, hb.2.2.2.1, hb.2.2.2.2, ?_, ?_⟩
    · obtain ⟨z, hzs, hzband⟩ := hb.2.1
      obtain ⟨x, hx, hex⟩ := hzband
      change Complex.exp (-I * (x : ℂ)) = z at hex
      refine ⟨x, hx, ?_⟩
      rw [hex]
      exact hzs
    · obtain ⟨z, hzs, hzout⟩ := hb.2.2.1
      obtain ⟨y, hy, hey⟩ := phase_of_unit (norm_of_mem_spectrum (hu s hs) hzs) (α s)
      have hys : Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ (W s) := by
        rw [← hey]
        exact hzs
      have hya : α s < y := by
        apply lt_of_le_of_ne hy.1
        intro he
        exact hb.2.2.2.1 (he ▸ hys)
      have hny : y ∉ Ioo (α s) (β s) := by
        intro hi
        exact hzout ⟨y, hi, hey.symm⟩
      have hyb : β s < y := by
        apply lt_of_le_of_ne (le_of_not_gt (fun h ↦ hny ⟨hya, h⟩))
        intro he
        exact hb.2.2.2.2 (he ▸ hys)
      exact ⟨y, ⟨hyb, hy.2⟩, hys⟩
end UnitaryProducts.PaperProof
