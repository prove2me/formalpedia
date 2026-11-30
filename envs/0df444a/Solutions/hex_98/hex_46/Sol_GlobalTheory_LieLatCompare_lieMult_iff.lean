-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.lieMult_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:01.950022+00:00
-- url     : https://prove2.me/submissions/57ec032d-f5f4-49c9-9f66-6f3cde282f2c

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Theorems.hex_90.hex_49.Thm_GlobalTheory_LieLatCompare_basis_iff_finrank
import Theorems.hex_07.hex_b1.Thm_GlobalTheory_LieLatCompare_under_inj
import Theorems.hex_d7.hex_c6.Thm_GlobalTheory_LieLatCompare_under_scale
import Theorems.hex_67.hex_f8.Thm_GlobalTheory_LieLatCompare_exists_eps
import Theorems.hex_a3.hex_cd.Thm_GlobalTheory_LieLatCompare_isLieEigen_iff
import Theorems.hex_1f.hex_80.Thm_GlobalTheory_LieLatCompare_mem_eig_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
namespace GlobalTheory.LieLatCompare
theorem _root_.solution (hx : IsUnivChart G n x) {k : Type} [Field k] [Algebra R k] (hB : CoordBC hx k) {O : Type}
    [CommRing O] (act : OAct O G) (τ : O →+* k) (N : ℕ) :
    LieMult act (Geo.Tor.spMap (algebraMap R k)) τ N ↔ Module.finrank k
      (⨅ a, LinearMap.ker (extendLin k (lieAct hx act a) - τ a • LinearMap.id) : Submodule k (Fin n → k)) = N := by
  have m := mem_eig_iff hx hB act τ
  obtain ⟨h1, h2, h3, h4, -⟩ := hB
  obtain ⟨e, he⟩ := exists_eps (G := G) (k := k)
  have inj : Function.Injective (tvecOver x : (Fin n → k) → _) := fun c c' h => (h2 _ (h1 c)).unique rfl h
  refine basis_iff_finrank (fun c => e (tvecOver x c)) (e.injective.comp inj) (fun c c' => by rw [h3, map_mul]) _
    (P := IsLieEigen act _ τ) (Q := fun d u v => under u = Geo.Tor.spMap (epsScale d) ≫ under v)
    (fun w => ?_) (fun d u c => ?_) N
  · obtain ⟨w, rfl⟩ := e.surjective w
    rw [isLieEigen_iff act τ w _ (he w)]
    constructor
    · rintro ⟨t1, t2⟩
      obtain ⟨c, rfl, -⟩ := h2 w t1
      exact ⟨c, (m c).2 t2, rfl⟩
    · rintro ⟨c, hc, hw⟩
      obtain rfl := e.injective hw
      exact ⟨h1 c, (m c).1 hc⟩
  · rw [under_inj, he, he, h4, under_scale]
end GlobalTheory.LieLatCompare
