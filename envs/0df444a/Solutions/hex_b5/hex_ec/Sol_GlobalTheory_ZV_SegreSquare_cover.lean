-- Prove2me | solution 1 for GlobalTheory.ZV.SegreSquare.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:08:41.498804+00:00
-- url     : https://prove2.me/submissions/d5811059-2ff1-4344-895a-cd552b1fc5bc

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Theorems.hex_00.hex_c6.Thm_GlobalTheory_ZV_SegreSquare_locus_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.SegreSquare
open GlobalTheory.SegreCoord
variable {X Y : Scheme.{0}} {σ τ : Type}
variable {M : LB X} {th : σ → M.Sec} {p q : Y ⟶ X} {M₂ : LB Y} {th₂ : σ × σ → M₂.Sec}
variable (hM : M.IsLB) (hM₂ : M₂.IsLB)
  (G : ∀ (y : Y) {j k : M.ι} {l : M₂.ι}, p y ∈ M.U j → q y ∈ M.U k → y ∈ M₂.U l →
    ∃ u : (Y.presheaf.stalk y)ˣ, ∀ i : σ × σ,
      gs p y _ ((th i.1).f j) * gs q y _ ((th i.2).f k) = u * gs (𝟙 Y) y _ ((th₂ i).f l))
include hM hM₂ G
namespace GlobalTheory.ZV.SegreSquare
theorem _root_.solution (hc : ⨆ i, Out.nonzeroLocus (th i) = ⊤) : ⨆ i, Out.nonzeroLocus (th₂ i) = ⊤ := by
  refine top_le_iff.1 fun y _ => ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show p y ∈ ⨆ i, Out.nonzeroLocus (th i) by rw [hc]; trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show q y ∈ ⨆ i, Out.nonzeroLocus (th i) by rw [hc]; trivial)
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨(i, j), ?_⟩
  rw [locus_eq hM hM₂ G]
  exact ⟨hi, hj⟩
end GlobalTheory.ZV.SegreSquare
