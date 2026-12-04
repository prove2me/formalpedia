-- Prove2me | solution 1 for GlobalTheory.PowTorusProj.exists_torus_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:51:36.805611+00:00
-- url     : https://prove2.me/submissions/e5c0a26e-1d65-419d-8457-505760bed12f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProductUniformizationTorusIsPower
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Theorems.hex_67.hex_88.Thm_GlobalTheory_PowTorusProj_exists_factor
import Theorems.hex_45.hex_06.Thm_GlobalTheory_PowTorusProj_char_prod
import Theorems.hex_a5.hex_b9.Thm_GlobalTheory_PowTorus_char_prod
import Theorems.hex_c2.hex_d3.Thm_GlobalTheory_PowTorus_exists_factor
import Theorems.hex_51.hex_33.Thm_GlobalTheory_PowTorus_gm_char_zero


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
open GlobalTheory GlobalTheory.PowTorusProj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PowTorus
namespace GlobalTheory.PowTorusProj
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (j : ℕ) (D D' : DegData R I) (A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G G' : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre D.toPre j) (pA : IsPowPolAV A' A j) (pG : IsPowGrp G' G j) (U' : Unif I D' A' G') (U : Unif I D A G) (_ : UnifPowOf2 pD pA pG U' U) (e : ℕ) (s : Fin j), ∃ t : splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D'.toPre.X ⟶ splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X, (U'.gt e).i ≫ (Over.pullback (thick R I e)).map (pG.pr s) = t ≫ (U.gt e).i ∧ ∀ χ : D.toPre.X, t.left.appTop.hom (charUnit _ D.toPre.X χ).val = (charUnit _ D'.toPre.X (pD.xe.symm (Pi.single s χ))).val := by
  intro R _ _ I j D D' A A' G G' _ _ _ _ pD pA pG U' U P e s
  choose h hh using exists_factor P.toUnifPowOf e
  refine ⟨h s, (hh s).symm, fun χ => fn_ext fun z _ => ?_⟩
  have E := char_prod P e h hh (pD.xe.symm (Pi.single s χ)) z
  rw [AddEquiv.apply_symm_apply, Finset.prod_eq_single s (fun k _ hk => by
    rw [Pi.single_eq_of_ne hk]; exact gm_char_zero _ z) (fun hi => (hi (Finset.mem_univ s)).elim),
    Pi.single_eq_same] at E
  have a := gs_pull (𝟙 _) (h s).left z ⊤ trivial (charUnit _ D.toPre.X χ).val
  rw [Category.id_comp] at a
  exact a.trans ((gs_unit _ z ⊤ trivial _).trans ((congrArg Units.val E.symm).trans
    (gs_unit _ z ⊤ trivial _).symm))
end GlobalTheory.PowTorusProj
