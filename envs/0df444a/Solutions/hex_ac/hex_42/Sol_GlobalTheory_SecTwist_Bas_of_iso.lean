-- Prove2me | solution 1 for GlobalTheory.SecTwist.Bas.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:03.921705+00:00
-- url     : https://prove2.me/submissions/7acd6531-460e-4ebc-9c02-9c43e4979f32

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_SecTwist_exists_rel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
namespace Bas
theorem _root_.solution {p : Y ⟶ Spec (CommRingCat.of R)} {A B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (H : LBIso A B)
    {n : ℕ} {b : Fin n → LB.Sec A} (hb : Bas p A b) : ∃ b' : Fin n → LB.Sec B, Bas p B b' := by
  obtain ⟨u, h₁, h₂⟩ := exists_rel hA hB H
  choose F hF using h₁
  refine ⟨fun i => F (b i), fun t => ?_⟩
  obtain ⟨s, hs⟩ := h₂ t
  have key : ∀ r y a c, y ∈ A.U a → y ∈ B.U c → (CmbAt p b r s a y ↔ CmbAt p (fun i => F (b i)) r t c y) := by
    intro r y a c ha hc
    unfold CmbAt
    rw [hs y a c ha hc, ← (u y a c).mul_right_inj, Finset.mul_sum]
    refine Eq.congr rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [hF (b i) y a c ha hc, mul_left_comm]
  have key' : ∀ r, Cmb p b r s ↔ Cmb p (fun i => F (b i)) r t := fun r =>
    ⟨fun h c y hc => by
      obtain ⟨a, ha⟩ := exists_chart hA y
      exact (key r y a c ha hc).1 (h a y ha), fun h a y ha => by
      obtain ⟨c, hc⟩ := exists_chart hB y
      exact (key r y a c ha hc).2 (h c y hc)⟩
  simpa only [← key'] using hb s
end Bas
end GlobalTheory.SecTwist
