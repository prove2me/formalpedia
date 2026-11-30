-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_gen_of_subcover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:34:27.253475+00:00
-- url     : https://prove2.me/submissions/463ffecd-2a15-4919-b6d7-8aff0661ea27

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
namespace GlobalTheory.GenLimit
theorem _root_.solution {Y : Scheme.{0}} {N : LB Y} (hN : N.IsLB) {J : Type} (W : J → Y.Opens)
    (hW : ∀ y, ∃ k, y ∈ W k) (a : J → N.ι) (ha : ∀ k, W k ≤ N.U (a k)) (u : ∀ k, Γ(Y, W k)ˣ)
    (hu : ∀ k l y, y ∈ W k → y ∈ W l →
      gm (𝟙 Y) y _ (u k) = gm (𝟙 Y) y _ (N.g (a k) (a l)) * gm (𝟙 Y) y _ (u l)) :
    ∃ t : LB.Gen N, t.IsGen := by
  have glue : ∀ i : N.ι, ∃ s : Γ(Y, N.U i)ˣ, ∀ k y, y ∈ N.U i → y ∈ W k →
      gm (𝟙 Y) y _ s = gm (𝟙 Y) y _ (N.g i (a k)) * gm (𝟙 Y) y _ (u k) := by
    intro i
    let v : ∀ k, Γ(Y, N.U i ⊓ W k)ˣ := fun k =>
      res (inf_le_inf_left _ (ha k)) (N.g i (a k)) * res inf_le_right (u k)
    have hv : ∀ k y, y ∈ N.U i ⊓ W k →
        gm (𝟙 Y) y _ (v k) = gm (𝟙 Y) y _ (N.g i (a k)) * gm (𝟙 Y) y _ (u k) := fun k y hy =>
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y _ hy _) (gm_res _ y _ hy _))
    obtain ⟨s, hs⟩ := glue_unit (N.U i) (fun k => N.U i ⊓ W k) (fun _ => inf_le_left)
      (fun y hy => by
        obtain ⟨k, hk⟩ := hW y
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hy, hk⟩) v (fun k l y hy => by
        rw [hv k y hy.1, hv l y hy.2, hu k l y hy.1.2 hy.2.2, ← _root_.mul_assoc,
          gm_cocycle hN (𝟙 Y) y hy.1.1 (ha k hy.1.2) (ha l hy.2.2)])
    refine ⟨s, fun k y hi hk => ?_⟩
    rw [← hv k y ⟨hi, hk⟩, ← hs k]
    exact (gm_res _ y _ (show y ∈ N.U i ⊓ W k from ⟨hi, hk⟩) _).symm
  choose s hs using glue
  refine ⟨⟨s⟩, fun i j => unit_ext fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := hW y
  refine (gm_res _ y _ hy _).trans (Eq.trans ?_
    ((map_mul _ _ _).trans (congrArg₂ (· * ·) rfl (gm_res _ y _ hy _))).symm)
  show gm (𝟙 Y) y _ (s i) = _ * gm (𝟙 Y) y _ (s j)
  rw [hs i k y hy.1 hk, hs j k y hy.2 hk, ← _root_.mul_assoc,
    gm_cocycle hN (𝟙 Y) y hy.1 hy.2 (ha k hk)]
end GlobalTheory.GenLimit
