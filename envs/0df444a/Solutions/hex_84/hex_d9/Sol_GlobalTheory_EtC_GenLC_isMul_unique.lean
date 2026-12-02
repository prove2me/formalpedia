-- Prove2me | solution 1 for GlobalTheory.EtC.GenLC.isMul_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:42:02.96352+00:00
-- url     : https://prove2.me/submissions/547c9211-b14f-411c-8430-2178452cd047

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsSepGlueOfSurjectiveFamilyStatement
import Definitions.hex_63.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeRankOneEtaleSheafEquivLocallyConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GenLC
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.GenLC
theorem _root_.solution {S U : Scheme.{0}} (s : U ⟶ S) (g : Sec F S) (φ : LocallyConstant U R) (x y : Sec F U)
    (hx : IsMul s g φ x) (hy : IsMul s g φ y) : x = y :=
  sep U (fun u => (fib φ u).toScheme) (fun u => (fib φ u).ι) (fun _ => inferInstance) (fib_cov φ) x y
    (fun u => by rw [hx _ _ (φ u) (fib_apply φ u), hy _ _ (φ u) (fib_apply φ u)])
end GlobalTheory.EtC.GenLC
