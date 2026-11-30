-- Prove2me | solution 1 for PositivityTheory.HtPt.Mb.LFlatten.Flatten.exists_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:47:49.689082+00:00
-- url     : https://prove2.me/submissions/59c3d8d1-d53d-4d82-8234-ee3ed9b6fd78

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f3.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLCentre
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Definitions.hex_43.hex_c5.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLPulllocCentre
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Definitions.hex_4a.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaSerre
import Definitions.hex_33.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MbLFlatten
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mb PositivityTheory.HtPt.Mb.LFlatten PositivityTheory.HtPt.Mb.LFlatten.Flatten
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace PositivityTheory.HtPt.Mb.LFlatten.Flatten
theorem _root_.solution {W : Type} [AddCommGroup W] [Module Ω W] {r n : ℕ} (b : Module.Basis (Fin r) Ω W)
    (z : Fin n → W) (hs : Submodule.span Ω (Set.range z) = ⊤) : ∃ c : Fin r → Fin n, b.det (z ∘ c) ≠ 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' Ω z
  rw [hs] at hspan
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let B : Module.Basis κ Ω W := Module.Basis.mk hli hspan.ge
  have hcard : Fintype.card κ = r := by
    have h1 := Module.finrank_eq_card_basis B
    have h2 := Module.finrank_eq_card_basis b
    rw [h1] at h2
    simpa using h2
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent Ω (z ∘ (a ∘ e)) := hli.comp e e.injective
  have hsp' : Submodule.span Ω (Set.range (z ∘ (a ∘ e))) = ⊤ := by
    rw [← Function.comp_assoc, EquivLike.range_comp]
    exact hspan
  have hu := b.isUnit_det (Module.Basis.mk hli' hsp'.ge)
  rw [Module.Basis.coe_mk] at hu
  exact hu.ne_zero
end PositivityTheory.HtPt.Mb.LFlatten.Flatten
