-- Prove2me | solution 1 for GlobalTheory.SW.Lev.mem_mapL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:10:57.324251+00:00
-- url     : https://prove2.me/submissions/830ff039-99ab-4d6d-9dc7-a7f663103ba9

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SW GlobalTheory.SW.Lev Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
theorem _root_.solution {γ : GL (Fin r) E} {L : Lt E r} {v : Fin r → E} :
    v ∈ mapL γ L ↔ lin γ⁻¹ v ∈ L  := by
  unfold mapL
  rw [Submodule.mem_map]
  have h1 : ∀ w : Fin r → E, lin γ (lin γ⁻¹ w) = w := by
    intro w
    show (γ : Matrix (Fin r) (Fin r) E) *ᵥ (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have h2 : ∀ w : Fin r → E, lin γ⁻¹ (lin γ w) = w := by
    intro w
    show (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) *ᵥ ((γ : Matrix (Fin r) (Fin r) E) *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  constructor
  · rintro ⟨w, hw, rfl⟩
    show lin γ⁻¹ (lin γ w) ∈ L
    rw [h2]; exact hw
  · intro h
    exact ⟨lin γ⁻¹ v, h, h1 v⟩

