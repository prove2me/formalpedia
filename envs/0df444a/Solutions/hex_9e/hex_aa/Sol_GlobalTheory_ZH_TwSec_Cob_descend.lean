-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.Cob.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:32:49.555209+00:00
-- url     : https://prove2.me/submissions/dd73f4bd-9131-42e0-857b-3a15d8d90c5c

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {X Y Z : Scheme.{0}} {I I' : Type}
variable {W : I → X.Opens} {W' : I' → X.Opens} {c c₁ : ∀ y : X, I → I → (X.presheaf.stalk y)ˣ}
  {c' : ∀ y : X, I' → I' → (X.presheaf.stalk y)ˣ}
namespace GlobalTheory.ZH.TwSec
namespace Cob
theorem _root_.solution (τ : I' → I) (le : ∀ i, W' i ≤ W (τ i)) (cov : ∀ i, ∀ y ∈ W i, ∃ i', τ i' = i ∧ y ∈ W' i')
    (one : ∀ y i, y ∈ W i → c y i i = 1) (h : Cob W' (fun y i j => c y (τ i) (τ j))) : Cob W c := by
  obtain ⟨u, hu⟩ := h
  have glue : ∀ i, ∃ s : Γ(X, W i)ˣ, ∀ i' (_ : τ i' = i) y, y ∈ W' i' →
      gm (𝟙 X) y (W i) s = gm (𝟙 X) y (W' i') (u i') := by
    intro i
    obtain ⟨s, hs⟩ := glue_unit (J := {i' // τ i' = i}) (W i) (fun p => W' p.1) (fun p => (le p.1).trans (by rw [p.2]))
      (fun y hy => by
        obtain ⟨i', e, h⟩ := cov i y hy
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i', e⟩, h⟩) (fun p => u p.1) (fun p q y hy => by
        have := hu y p.1 q.1 hy.1 hy.2
        dsimp only at this
        rw [this, p.2, q.2, one y i (by rw [← p.2]; exact le p.1 hy.1), _root_.one_mul])
    exact ⟨s, fun i' e y hy => by rw [← hs ⟨i', e⟩, gm_res _ y _ hy]⟩
  choose s hs using glue
  refine ⟨s, fun y i j hi hj => ?_⟩
  obtain ⟨i', rfl, hi'⟩ := cov i y hi
  obtain ⟨j', rfl, hj'⟩ := cov j y hj
  rw [hs _ i' rfl y hi', hs _ j' rfl y hj', hu y i' j' hi' hj']
end Cob
end GlobalTheory.ZH.TwSec
