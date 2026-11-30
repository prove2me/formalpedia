-- Prove2me | solution 1 for GlobalTheory.SqLift.schemeFil_eq_liftFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:18:06.893127+00:00
-- url     : https://prove2.me/submissions/0efc708c-cf05-4b2a-bbcb-46188d45919d

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_Cris_IsMor_of_dividedPowersZeroIdeal
import Theorems.hex_f1.hex_1e.Thm_GlobalTheory_DeRham_GrpMor_coe_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_79.hex_b2.Thm_GlobalTheory_DeRham_crysToDR_apply
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqLift
variable {R : Type} [CommRing R] {I : Ideal R}
namespace GlobalTheory.SqLift
theorem _root_.solution (κ : DividedPowers I) {S : Scheme.{0}} {t : S ⟶ Sp R} {A₀ : Over S} [GrpObj A₀]
    {A : Over (Sp R)} [GrpObj A] {i : A₀.left ⟶ A.left} (h : IsGrpPullback A₀ A t i) (hp : AllPrim (dp0 R) (𝟙 _) A) :
    schemeFil κ A₀ A i h.1.w = liftFil κ h := by
  ext d
  change d ∈ (primitiveCrystalHodgeLiftClasses κ A₀ A i h.1.w).dualAnnihilator ↔ crysToDR κ h d ∈ (PrimitiveSubmodule A).dualAnnihilator
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  constructor
  · intro hd x hx
    rw [crysToDR_apply]
    apply hd
    show (((liftMor κ h).pull x : prim κ t A₀) : Cris.H1 κ (A₀.hom ≫ t)) ∈
      (F1 (A.hom ≫ 𝟙 _)).map (IsMor.of_dividedPowersZeroIdeal (s := A.hom ≫ 𝟙 _) κ (s' := A₀.hom ≫ t) (σ := RingHom.id R)
        (φ := i) (by rw [Cris.spMap_id, Category.comp_id, Category.comp_id, h.1.w])).pull1
    rw [GrpMor.coe_pull]
    exact Submodule.mem_map_of_mem hx
  · intro hd y hy
    have hy' : (y : Cris.H1 κ (A₀.hom ≫ t)) ∈
        (F1 (A.hom ≫ 𝟙 _)).map (IsMor.of_dividedPowersZeroIdeal (s := A.hom ≫ 𝟙 _) κ (s' := A₀.hom ≫ t)
          (σ := RingHom.id R) (φ := i)
          (by rw [Cris.spMap_id, Category.comp_id, Category.comp_id, h.1.w])).pull1 := hy
    obtain ⟨c, hc, hcy⟩ := Submodule.mem_map.mp hy'
    have hcp : c ∈ primDR A := by
      rw [show primDR A = ⊤ from hp]
      exact Submodule.mem_top
    have key := hd ⟨c, hcp⟩ hc
    rw [crysToDR_apply] at key
    have hpy : (liftMor κ h).pull ⟨c, hcp⟩ = y := by
      apply Subtype.ext
      rw [GrpMor.coe_pull]
      exact hcy
    rw [hpy] at key
    exact key
end GlobalTheory.SqLift
