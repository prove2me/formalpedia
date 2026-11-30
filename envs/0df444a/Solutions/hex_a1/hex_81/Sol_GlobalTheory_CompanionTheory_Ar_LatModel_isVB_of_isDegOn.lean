-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.isVB_of_isDegOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:58:06.745247+00:00
-- url     : https://prove2.me/submissions/859ba767-56cc-487c-9a3b-12000144ff01

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_ratio_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {y : (Σ k, ι k) → Ω}
    (hT : CoordTie o ξ (seg y)) {a : K → ℤ} {e₀ : E} {L : Lat ξ E} (hL : L.IsDegOn Set.univ y a e₀) :
    L.IsVB 1 (Submodule.span Ω {e₀}) := by
  intro p _
  obtain ⟨c, hc⟩ := hT.cover p
  obtain ⟨U, -, hU⟩ := hT.affine c hc.1
  have hne : (∏ k, y ⟨k, c k⟩ ^ a k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (ratio_mem hc k (c k)).1
  refine ⟨U, (hU p.1).2 ⟨p.2, hc⟩, fun _ => (∏ k, y ⟨k, c k⟩ ^ a k) • e₀, ?_, fun q _ hq => ⟨?_, ?_⟩⟩
  · rw [Set.range_const, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hne)]
  · rw [linearIndependent_unique_iff]; exact smul_ne_zero hne hL.1
  · obtain ⟨_, hq'⟩ := (hU q.1).1 hq
    rw [Set.range_const]
    exact hL.2 q trivial c hq'
end GlobalTheory.CompanionTheory.Ar.LatModel
