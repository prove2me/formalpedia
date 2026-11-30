-- Prove2me | solution 1 for GlobalTheory.Algebraise.exists_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:05.402709+00:00
-- url     : https://prove2.me/submissions/0fefea3c-ef75-43b5-bedc-6dbfec766e64

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_c2.hex_db.Thm_GlobalTheory_Algebraise_exists_conv
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {X X' Y Y₂ Z : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.Algebraise
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (g : Y ⟶ X) (g' : Y ⟶ X') (v : LB.Iso (L'.pull g') (L.pull g))
    (hv : v.IsGen) {n : ℕ} (b : H0 L n) :
    ∃ s : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => g') (fun _ => (n : ℤ))),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : L.ι) (j' : L'.ι), g (r z) ∈ L.U j → g' (r z) ∈ L'.U j' →
        vl b (r ≫ g) z (fun _ => j) = (gw v r z j (fun _ => j')).val ^ n *
          gs r z (LB.wchart L' (fun _ : Fin 1 => g') (fun _ => j')) (s.f fun _ => j') := by
  obtain ⟨a, ha, -⟩ := SecPull.existsUnique_secPull X Y X Y L (L'.pull g') g hL (LB.isLB_pull hL' g') v hv (Fin 1)
    (fun _ => 𝟙 Y) (fun _ => 𝟙 X) (fun _ => (n : ℤ)) g (fun _ => by simp) b
  obtain ⟨s, hs⟩ := exists_conv g' a
  refine ⟨s, fun Z r z j j' hj hj' => ?_⟩
  rw [hs Z r z j' hj']
  refine (ha Z r z (fun _ => j) (fun _ _ => j') (fun _ => hj) (fun _ => mem_pull.2 hj')).trans ?_
  rw [Fin.prod_univ_one, Category.comp_id, zpow_natCast, Units.val_pow_eq_pow_val]
end GlobalTheory.Algebraise
