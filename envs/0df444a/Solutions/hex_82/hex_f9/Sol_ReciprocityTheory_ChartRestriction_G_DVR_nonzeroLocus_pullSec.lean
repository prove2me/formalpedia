-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.nonzeroLocus_pullSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:53.299878+00:00
-- url     : https://prove2.me/submissions/dd626049-886a-4a72-957f-5bbc53d68aea

import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ac.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenAmple
import Theorems.hex_c7.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mem_nonzeroLocus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {Y : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution {X Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (s : LB.Sec (LB.LinComb L φ ε)) (h : Z ⟶ Y) : h ⁻¹ᵁ nonzeroLocus s ≤ nonzeroLocus (pullSec L φ ε s h) := by
  intro z hz
  have hz' : h z ∈ nonzeroLocus s := hz
  rw [mem_nonzeroLocus] at hz' ⊢
  obtain ⟨j, hj⟩ := hz'
  refine ⟨j, ?_⟩
  have hw : h z ∈ (LB.LinComb L φ ε).U j := Y.basicOpen_le _ hj
  have hzw : z ∈ (LB.LinComb L (fun k => h ≫ φ k) ε).U j := by
    simp only [LB.LinComb, LB.wchart, TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage,
      SetLike.mem_coe] at hw ⊢
    intro k
    exact hw k
  have hb : z ∈ Z.basicOpen ((h.app ((LB.LinComb L φ ε).U j)).hom (s.f j)) := by
    have e := Scheme.preimage_basicOpen h (s.f j)
    first
    | (rw [← e]; exact hj)
    | (change z ∈ Z.basicOpen (h.app _ (s.f j)); rw [← e]; exact hj)
    | exact e ▸ hj
  simp only [pullSec, rs]
  first
  | (rw [Scheme.basicOpen_res]; exact ⟨hzw, hb⟩)
  | exact ⟨hzw, hb⟩
  | (simp only [Scheme.basicOpen_res]; exact ⟨hzw, hb⟩)
end ReciprocityTheory.ChartRestriction.G.DVR
