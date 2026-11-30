-- Prove2me | solution 1 for SphereOddDegree.opcyclesMap_descOpcycles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:56.408103+00:00
-- url     : https://prove2.me/submissions/43c40634-ce95-49c7-bd8b-5bc4f46cb1a3

import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib
import Definitions.hex_ae.hex_02.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0PathConnected

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {C : Type*} [Category C] [Abelian C] {K L : HomologicalComplex C (ComplexShape.down ℕ)} (φ : K ⟶ L)
    {A : C} (kL : L.X 0 ⟶ A) (kK : K.X 0 ⟶ A)
    (prev_zero : (ComplexShape.down ℕ).prev 0 = 1)
    (hkL : L.d 1 0 ≫ kL = 0) (hkK : K.d 1 0 ≫ kK = 0)
    (h_comm : φ.f 0 ≫ kL = kK) :
    HomologicalComplex.opcyclesMap φ 0 ≫ L.descOpcycles kL 1 prev_zero hkL =
      K.descOpcycles kK 1 prev_zero hkK := by
  have : Epi (K.pOpcycles 0) := inferInstance
  rw [← cancel_epi (K.pOpcycles 0)]
  rw [← Category.assoc, HomologicalComplex.p_opcyclesMap]
  rw [Category.assoc, HomologicalComplex.p_descOpcycles, h_comm, HomologicalComplex.p_descOpcycles]
end SphereOddDegree
