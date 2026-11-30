-- Prove2me | solution 1 for GlobalTheory.Specialise.exists_hasCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:20:30.472128+00:00
-- url     : https://prove2.me/submissions/5fcdf21a-a9b3-4968-a488-0a0c440b5d39

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_e4.hex_92.Thm_GlobalTheory_Specialise_hasCoords_ratio
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {A : Type} [CommRing A] {X Y : Scheme.{0}} {H : LB X} {ι : Type*} {t : ι → LB.Sec H}
  {x : Sp A ⟶ X} {c : ι → A}
namespace GlobalTheory.Specialise
theorem _root_.solution [IsLocalRing A] (hcov : ⨆ l, nonzeroLocus (t l) = ⊤) (x : Sp A ⟶ X) :
    ∃ c, HasCoords x t c := by
  obtain ⟨m, hm⟩ := exists_le_preimage_of_iSup_eq_top x hcov
  choose ρ hρ using fun l => exists_isRatio (t l) (t m)
  exact ⟨_, hasCoords_ratio hm hρ⟩
end GlobalTheory.Specialise
