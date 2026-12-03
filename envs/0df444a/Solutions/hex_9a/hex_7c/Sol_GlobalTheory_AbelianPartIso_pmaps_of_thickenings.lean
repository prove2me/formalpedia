-- Prove2me | solution 1 for GlobalTheory.AbelianPartIso.pmaps_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:55:21.627876+00:00
-- url     : https://prove2.me/submissions/ec1a834a-c4ce-437e-b66e-4503f3f37254

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Theorems.hex_12.hex_56.Thm_GlobalTheory_AbelianPartIso_fn_eq_of_thickenings
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.AbelianPartIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.AbelianPartIso
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} (hL : L.IsLB)
    (hL' : L'.IsLB) {F : X' ⟶ X} (w : LB.Iso L' (L.pull F)) (hw : w.IsGen)
    (s' : Spec (CommRingCat.of R) ⟶ X') (s : Spec (CommRingCat.of R) ⟶ X) (hs : s' ≫ F = s)
    (a : LB.Gen (L'.pull s')) (ha : a.IsGen) (t : LB.Gen (L.pull s)) (ht : t.IsGen)
    (h : ∀ (e : ℕ) (z) (p : L.ι) (q : L'.ι), (thick R I e ≫ s) z ∈ L.U p →
      (thick R I e ≫ s') z ∈ L'.U q →
      gm (thick R I e) z ((L.pull s).U (fun _ => p)) (t.s (fun _ => p)) =
        gw w (thick R I e ≫ s') z p q *
          gm (thick R I e) z ((L'.pull s').U (fun _ => q)) (a.s (fun _ => q))) :
    PMaps w (K := PUnit) (fun _ => s') (fun _ => s) (fun _ => 1) a t (𝟙 _) := by
  subst hs
  obtain ⟨p₀, hp₀⟩ := exists_chart hL ((s' ≫ F) (IsLocalRing.closedPoint R))
  obtain ⟨q₀, hq₀⟩ := exists_chart hL' (s' (IsLocalRing.closedPoint R))
  have hp : ∀ x, (s' ≫ F) x ∈ L.U p₀ := fun x =>
    ((IsLocalRing.specializes_closedPoint (R := R) x).map (s' ≫ F).continuous).mem_open
      (L.U p₀).isOpen hp₀
  have hq : ∀ x, s' x ∈ L'.U q₀ := fun x =>
    ((IsLocalRing.specializes_closedPoint (R := R) x).map s'.continuous).mem_open
      (L'.U q₀).isOpen hq₀
  have l₁ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ (L.pull (s' ≫ F)).U (fun _ => p₀) :=
    fun x _ => mem_pull.2 (hp x)
  have l₂ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ (L'.pull s').U (fun _ => q₀) :=
    fun x _ => mem_pull.2 (hq x)
  have l₃ : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤
      s' ⁻¹ᵁ ((L.pull F).U (fun _ => p₀) ⊓ L'.U q₀) :=
    fun x _ => ⟨mem_pull.2 (hp x), hq x⟩
  have ev₁ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of R)) (z : Z),
      gm r z ⊤ (res l₁ (t.s (fun _ => p₀))) =
        gm r z ((L.pull (s' ≫ F)).U (fun _ => p₀)) (t.s (fun _ => p₀)) :=
    fun Z r z => gm_res r z l₁ trivial _
  have ev₂ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of R)) (z : Z),
      gm r z ⊤ (res l₃ (pullU s' _ (w.s (fun _ => p₀, q₀))) * res l₂ (a.s (fun _ => q₀))) =
        gw w (r ≫ s') z p₀ q₀ * gm r z ((L'.pull s').U (fun _ => q₀)) (a.s (fun _ => q₀)) :=
    fun Z r z => (map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((gm_res r z l₃ trivial _).trans (gm_pull r s' z _ (l₃ (Set.mem_univ (r z))) _))
      (gm_res r z l₂ trivial _))
  have key : res l₁ (t.s (fun _ => p₀)) =
      res l₃ (pullU s' _ (w.s (fun _ => p₀, q₀))) * res l₂ (a.s (fun _ => q₀)) := by
    refine Units.ext (fn_eq_of_thickenings hI ⊤ rfl _ _ fun e z => ?_)
    rw [gs_unit _ z ⊤ trivial, gs_unit _ z ⊤ trivial, ev₁, ev₂, h e z p₀ q₀ (hp _) (hq _)]
  intro Z r z p q hpz hqz
  have E := (ev₁ Z r z).symm.trans ((congrArg (gm r z ⊤) key).trans (ev₂ Z r z))
  have a₁ := gen_trans ht r z (j := p) (j' := fun _ => p₀) (Set.mem_iInter.2 hpz) (l₁ (Set.mem_univ _))
  have a₂ := gen_trans ha r z (j := q) (j' := fun _ => q₀) (Set.mem_iInter.2 hqz) (l₂ (Set.mem_univ _))
  have a₃ := (isGen_iff w).1 hw Z (r ≫ s') z (p PUnit.unit) p₀ (q PUnit.unit) q₀ (hpz _) (hp _)
    (hqz _) (hq _)
  rw [Category.comp_id, a₁, a₂, Fintype.prod_unique, zpow_one, a₃]
  refine (congrArg _ E).trans ?_
  simp only [trF, Fintype.prod_unique, zpow_one, Category.assoc, PUnit.default_eq_unit]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.AbelianPartIso
