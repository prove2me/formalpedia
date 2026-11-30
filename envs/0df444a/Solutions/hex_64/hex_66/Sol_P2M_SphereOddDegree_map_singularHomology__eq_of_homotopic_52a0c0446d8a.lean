-- Prove2me | solution 1 for P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_52a0c0446d8a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:35.153518+00:00
-- url     : https://prove2.me/submissions/a9d89eef-8a68-4078-9d49-9d22a25ef456

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Theorems.hex_c4.hex_e0.Thm_SphereOddDegree_singularPrismOperator
import Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic


set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g :=
  singularHomologyMap_eq_of_homotopic singularPrismOperator h n
end SphereOddDegree
