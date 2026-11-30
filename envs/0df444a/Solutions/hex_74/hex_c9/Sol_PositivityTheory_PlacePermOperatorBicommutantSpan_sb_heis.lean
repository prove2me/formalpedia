-- Prove2me | solution 1 for PositivityTheory.PlacePermOperatorBicommutantSpan.sb_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:07:19.137234+00:00
-- url     : https://prove2.me/submissions/e7c944b6-5ff4-44c0-a9e0-9ab0edacd742

import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_ThetaDilations_IsOpenCoset
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_CoreStatements_ThetaDilations_SqPosOfNe
import Theorems.hex_e7.hex_b0.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_chi
import Theorems.hex_ef.hex_43.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_homeo
import Theorems.hex_4c.hex_53.Thm_PositivityTheory_PlacePermOperatorBicommutantSpan_sb_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Set Matrix
open scoped ENNReal ComplexConjugate MatrixGroups
noncomputable section
open PositivityTheory PositivityTheory.PlacePermOperatorBicommutantSpan
open GlobalTheory.CompanionTheory.SW.Core
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]
variable [TopologicalSpace R] [MeasurableSpace R] {ψ : AddChar R ℂ} {h : R} {B : Matrix ι ι R} {μ : Measure (ι → R)}
variable (H : NAQuad ψ h B μ)
include H
namespace PositivityTheory.PlacePermOperatorBicommutantSpan
theorem _root_.solution (x y : ι → R) {φ : (ι → R) → ℂ} (hφ : SB φ) : SB (Heisenberg₂ ψ h B x y φ) := by
  have hD := H.2.2.2.2.2
  have := hD.1
  have e : Heisenberg₂ ψ h B x y φ =
      ψ (h * (x ⬝ᵥ (B *ᵥ y))) • fun u => (φ ∘ Homeomorph.addRight x) u * chiB ψ B u y := by
    funext u
    simp only [Heisenberg₂, chiB, AddChar.map_add_eq_mul, Pi.smul_apply, smul_eq_mul, Function.comp, Homeomorph.coe_addRight]
    ring
  exact e ▸ sb_smul _ (sb_chi hD (sb_homeo hφ _) y)
end PositivityTheory.PlacePermOperatorBicommutantSpan
