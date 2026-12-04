-- Prove2me | solution 1 for GlobalTheory.AbLocusOpen.isProper_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:17:05.477488+00:00
-- url     : https://prove2.me/submissions/be1b0e54-097a-41cc-b8f6-e15ebd21f4cf

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Theorems.hex_8e.hex_85.Thm_GlobalTheory_AbLocusOpen_isProper_of_subsingleton
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_e2.hex_39.Thm_GlobalTheory_SemiAbTorsionCount_divisible_and_card
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SemiAbTorsionCount_nonempty_torus_points_mulEquiv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_92.hex_3f.Thm_GlobalTheory_card_torsion_mul_card_toric_torsion
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLocusOpen
namespace GlobalTheory.AbLocusOpen
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G] (hG : IsSemiAbelian G)
    (T : TorusExtension G) {g n : ℕ} (hg : SmoothOfRelativeDimension g G.hom) (h2 : 2 ≤ n) (hn : (n : k) ≠ 0)
    (x : Fin (n ^ (2 * g)) → {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ n = 1}) (hx : Function.Injective x) :
    IsProper G.hom := by
  letI := T.addCommGroup
  letI := T.grpB
  have := T.free
  have := T.finite
  have := T.i_hom
  have hc := card_torsion_mul_card_toric_torsion k G T g n hG hg hn
  have h0 : n ^ (2 * g) ≠ 0 := pow_ne_zero _ (by omega)
  have f₁ := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (hc ▸ h0))
  have f₂ := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul (hc ▸ h0))
  have hle := Nat.card_le_card_of_injective x hx
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hd : Nat.card {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ n = 1 ∧ ∃ y, x = y ≫ T.i} ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rw [hc, Nat.mul_one]; exact hle) (Nat.pos_of_ne_zero (left_ne_zero_of_mul (hc ▸ h0)))
  obtain ⟨e⟩ := SemiAbTorsionCount.nonempty_torus_points_mulEquiv k T.X
  have hcard := (SemiAbTorsionCount.divisible_and_card e n hn).2
  let i := IsMonHom.monoidHom T.i (𝟙_ (Over (Sp k)))
  have hi : Function.Injective i := fun a b h => T.isKernel.hom_ext h (toUnit_unique _ _)
  have h3 := Nat.card_le_card_of_injective
    (fun t : {t : 𝟙_ (Over (Sp k)) ⟶ splitTorus (Sp k) T.X // t ^ n = 1} =>
      (⟨i t.1, by rw [← map_pow, t.2, map_one], t.1, rfl⟩ :
        {x : 𝟙_ (Over (Sp k)) ⟶ G // x ^ n = 1 ∧ ∃ y, x = y ≫ T.i}))
    fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  rw [hcard] at h3
  have h4 : Module.finrank ℤ T.X = 0 := by
    by_contra hne
    exact absurd (h3.trans hd) (not_le.2 (Nat.one_lt_pow hne h2))
  exact isProper_of_subsingleton G T (Module.finrank_zero_iff.1 h4)
end GlobalTheory.AbLocusOpen
