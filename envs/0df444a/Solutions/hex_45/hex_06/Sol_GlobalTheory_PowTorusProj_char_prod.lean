-- Prove2me | solution 1 for GlobalTheory.PowTorusProj.char_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:08.727387+00:00
-- url     : https://prove2.me/submissions/9fb38765-f001-461d-841e-31ab38dd9f76

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProductUniformizationTorusIsPower
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Theorems.hex_57.hex_83.Thm_GlobalTheory_PowTorus_box_gen_val_along
import Theorems.hex_ee.hex_1b.Thm_GlobalTheory_PowTorus_prod_on_torus
import Theorems.hex_c3.hex_d3.Thm_GlobalTheory_PowTorus_val_on_torus
import Theorems.hex_d8.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_idx_exists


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
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {j : ℕ} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {pD : IsPowDeg D'.toPre D.toPre j} {pA : IsPowPolAV A' A j} {pG : IsPowGrp G' G j}
  {U' : Unif I D' A' G'} {U : Unif I D A G}
set_option maxHeartbeats 800000
namespace GlobalTheory.PowTorusProj
theorem _root_.solution (P : UnifPowOf2 pD pA pG U' U) (e : ℕ)
    (h : Fin j → (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D'.toPre.X ⟶
        splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X))
    (hh : ∀ i, h i ≫ (U.gt e).i = (U'.gt e).i ≫ (Over.pullback (thick R I e)).map (pG.pr i))
    (x : D'.toPre.X) (z : (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D'.toPre.X).left) :
    gm (𝟙 _) z ⊤ (charUnit _ D'.toPre.X x) = ∏ i, gm (h i).left z ⊤ (charUnit _ D.toPre.X (pD.xe x i)) := by
  obtain ⟨J, hJ₀⟩ := TLinPf.idx_exists D.toPre.P.L D.toPre.P.isLB z
  have hJ : Good D.toPre.P.L z J := hJ₀
  obtain ⟨J', hJ₁⟩ := TLinPf.idx_exists D'.toPre.P.L D'.toPre.P.isLB z
  have hJ' : Good D'.toPre.P.L z J' := hJ₁
  obtain ⟨hψ, H⟩ := P.t_pr e x
  have E := box_gen_val_along pD.w hψ _ (fun i => (U.gt e).t (pD.xe x i)) H (U'.gt e).i.left z hJ hJ'
  have E₁ := prod_on_torus (U'.gt e) x (omB pD z J J')
  have E₂ := val_on_torus (U'.gt e) x hJ' (𝟙 _)
  rw [Category.id_comp] at E₂
  refine E₂.symm.trans ((_root_.one_mul _).symm.trans ((congrArg (· * _) E₁.symm).trans
    (E.trans (Finset.prod_congr rfl fun i _ => ?_))))
  refine Eq.trans ?_ (val_on_torus (U.gt e) (pD.xe x i) hJ (h i))
  rw [hh i]
  rfl
end GlobalTheory.PowTorusProj
