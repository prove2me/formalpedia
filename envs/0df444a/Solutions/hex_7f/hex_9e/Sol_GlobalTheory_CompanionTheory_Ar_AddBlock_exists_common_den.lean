-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.exists_common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:18.263131+00:00
-- url     : https://prove2.me/submissions/f368b9fa-0d97-49cf-b098-323d527994d7

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_d8.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution {κ' : Type} [Finite κ'] {U : X.Opens} (hU : IsAffineOpen U)
    (hV : genPt ξ ∈ U) (p : Cpt ξ) (hp : p.1 ∈ U) (a : κ' → Ω) (ha : ∀ l, a l ∈ regAt ξ p) :
    ∃ g : Γ(X, U), p.1 ∈ X.basicOpen g ∧ ∀ l, ∃ f, val ξ U hV g * a l = val ξ U hV f := by
  classical
  have := Fintype.ofFinite κ'
  have key : ∀ T : Finset κ', ∃ g : Γ(X, U), p.1 ∈ X.basicOpen g ∧
      ∀ l ∈ T, ∃ f, val ξ U hV g * a l = val ξ U hV f := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [X.mem_basicOpen _ _ hp, map_one]
      exact isUnit_one
    | insert l T _ ih =>
      obtain ⟨g, hg, h⟩ := ih
      obtain ⟨f', g', hg', h'⟩ := exists_den hU hV p hp (a l) (ha l)
      refine ⟨g * g', ?_, ?_⟩
      · rw [Scheme.basicOpen_mul]
        exact ⟨hg, hg'⟩
      · intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact ⟨g * f', by rw [map_mul, map_mul, _root_.mul_assoc, h']⟩
        · obtain ⟨f, hf⟩ := h m hm
          exact ⟨f * g', by rw [map_mul, map_mul, mul_right_comm, hf]⟩
  obtain ⟨g, hg, h⟩ := key Finset.univ
  exact ⟨g, hg, fun l => h l (Finset.mem_univ l)⟩
end GlobalTheory.CompanionTheory.Ar.AddBlock
