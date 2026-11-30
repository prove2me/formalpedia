-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_upK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:05.763652+00:00
-- url     : https://prove2.me/submissions/d6cf9d42-064a-4550-b0f3-c710e45e4a00

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_36.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecMoveK
import Theorems.hex_2e.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_of_units
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_db.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_pw
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K']
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
  {φ' : K → (Y ⟶ X')} {ε : K → ℤ}
include hw hL hL'
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (s : LB.Sec (LB.LinComb L' φ' ε)) : ∃ s' : LB.Sec (LB.LinComb L (fun k => φ' k ≫ F) ε),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) J J', Good L z J → Good L' z J' → sval s' r z J =
      (pw w φ' ε r z (fun k => J (r ≫ φ' k ≫ F)) fun k => J' (r ≫ φ' k)).val * sval s r z J' := by
  choose u hu using fun p q => exists_pw w φ' ε p q
  have e : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q, r z ∈ LB.wchart L' φ' q ⊓ LB.wchart L (fun k => φ' k ≫ F) p →
      gm r z _ (res (inf_comm _ _).le (u p q)) = pw w φ' ε r z p q := fun Z r z p q h =>
    (gm_res r z _ h _).trans (hu p q Z r z ⟨h.2, h.1⟩)
  obtain ⟨s', hs⟩ := sec_of_units hL' hL (ε' := ε) (fun q p => res (inf_comm _ _).le (u p q)) (fun y q q' p p' a b c d => by
    rw [e _ _ y p q ⟨a, c⟩, e _ _ y p' q' ⟨b, d⟩, pw_trans hw φ' ε (𝟙 Y) y c d a b, _root_.mul_assoc, _root_.mul_assoc,
      mul_left_comm (trF φ' ε (𝟙 Y) y q q')⁻¹, inv_mul_cancel, _root_.mul_one]) s
  exact ⟨s', fun Z r z J J' hJ hJ' => (hs Z r z _ _ (hJ'.mem _ r) (hJ.mem _ r)).trans
    (congrArg (·.val * _) (e Z r z _ _ ⟨hJ'.mem _ r, hJ.mem _ r⟩))⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
