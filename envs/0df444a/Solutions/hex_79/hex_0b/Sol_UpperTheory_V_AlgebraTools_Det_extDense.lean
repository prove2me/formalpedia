-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Det.extDense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:20:02.503606+00:00
-- url     : https://prove2.me/submissions/d73c3cad-222a-4d5b-b34e-381db894f1f9

import Definitions.hex_76.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_RepAlg
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_0e.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ExtDense
import Theorems.hex_6f.hex_16.Thm_UpperTheory_V_CA_d_gext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.W
namespace UpperTheory.V.AlgebraTools.Det
theorem _root_.solution :
    ∀ {n : ℕ} {A G : Type} [CommRing A] [Group G] [TopologicalSpace A] [T2Space A] [TopologicalSpace G] (D D' : GDet n A G) (S : Set G), Dense S →
    (∀ i ≤ n, Continuous fun g : G => D.lam i (MonoidAlgebra.single g 1)) →
    (∀ i ≤ n, Continuous fun g : G => D'.lam i (MonoidAlgebra.single g 1)) →
    (∀ g ∈ S, D.chi (MonoidAlgebra.single g 1) = D'.chi (MonoidAlgebra.single g 1)) → D = D' := by
  intro n A G _ _ _ _ _ D D' S hS hc hc' hchi
  apply UpperTheory.V.CA.d_gext
  intro g i _ hi
  have h := Continuous.ext_on hS (hc i hi) (hc' i hi) (fun x hx => by
    show (-1) ^ i * (D.chi _).coeff (n - i) = (-1) ^ i * (D'.chi _).coeff (n - i)
    rw [hchi x hx])
  exact congrFun h g
end UpperTheory.V.AlgebraTools.Det
