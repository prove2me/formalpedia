-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Vert.ne_zero_of_genUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:06.950208+00:00
-- url     : https://prove2.me/submissions/f934adf9-7f9a-47eb-b50a-95417c20d610

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Theorems.hex_8e.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Vert_aeval_eq_zero_of_mem
import Theorems.hex_1f.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Vert_coord_ne_zero
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Vert_charZero_of_horizontal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Vert
theorem _root_.solution {y : (Σ k, ι k) → Ω} {d : ℕ} (hA : IsArithVar (mCoordIdeal y) d) {a : K → ℤ} {u : Ω}
    (H : GenUnit y a u) : u ≠ 0 := by
  obtain ⟨-, ⟨-, -, hR⟩, hH, -⟩ := hA
  haveI := charZero_of_horizontal y hH
  have hy : y ∈ ptsOver Ω (mCoordIdeal y) :=
    ⟨fun k => let ⟨i, hi⟩ := hR k; ⟨i, coord_ne_zero y hi⟩, fun f hf => aeval_eq_zero_of_mem y hf⟩
  obtain ⟨v, hv0, dg, dh, g, h, -, -, -, hgy, hhy, hgz⟩ := H Ω y hy
  intro hu
  rw [hu, zero_mul] at hgy
  rw [hgy] at hgz
  exact mul_ne_zero hv0 hhy hgz.symm
end GlobalTheory.CompanionTheory.Ar.Vert
