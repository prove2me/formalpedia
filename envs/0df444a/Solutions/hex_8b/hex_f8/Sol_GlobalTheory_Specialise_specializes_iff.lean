-- Prove2me | solution 1 for GlobalTheory.Specialise.specializes_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:30:21.116378+00:00
-- url     : https://prove2.me/submissions/a35f3cd4-6948-48ff-84a3-146375282873

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_Specialise_Specializes_over_right
import Theorems.hex_9d.hex_34.Thm_GlobalTheory_Specialise_Specializes_hasCoords
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_Specialise_exists_specializes
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}} {p : X ⟶ S}
  {H : LB X} {ι : Type} {t : ι → LB.Sec H} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {r : ι → R}
namespace GlobalTheory.Specialise
theorem _root_.solution [S.IsSeparated] (ht : EmbedsBy p t) (hi : Function.Injective i) (ev : R →+* C)
    (hb : x ≫ p = spMap i ≫ b) (hx : HasCoords x t fun l => i (r l)) {m : ι} (hm : ev (r m) ≠ 0) (y : Sp C ⟶ X) :
    Specializes hi ev p b x y ↔ y ≫ p = spMap ev ≫ b ∧ HasCoords y t fun l => ev (r l) := by
  refine ⟨fun h => ⟨h.over_right, h.hasCoords ht.1 hx hm⟩, fun h => ?_⟩
  obtain ⟨y', h'⟩ := exists_specializes ht hi ev hb hx hm
  rw [h.2.ext ht (h.1.trans h'.over_right.symm) (h'.hasCoords ht.1 hx hm) hm.isUnit]
  exact h'
end GlobalTheory.Specialise
