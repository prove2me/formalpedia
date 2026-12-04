-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentFinite.subsingleton_laurent_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:35:41.223154+00:00
-- url     : https://prove2.me/submissions/2c46aad5-b6f4-44a4-ae35-e7188b4db471

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijective
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraStrictlyHenselianInductionStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebra
import Theorems.hex_50.hex_52.Thm_GlobalTheory_EtC_LaurentFinite_subsingleton_of_ringEquiv
import Theorems.hex_e2.hex_2d.Thm_GlobalTheory_EtC_LaurentFinite_laurentProd_injective
import Theorems.hex_a3.hex_fd.Thm_GlobalTheory_EtC_LaurentFinite_laurentProd_surjective
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_EtC_ProdCoh_ht_prod_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentFinite
namespace GlobalTheory.EtC.LaurentFinite
theorem _root_.solution (q : ℕ) (n i : ℤ) (T₁ T₂ : Type) [CommRing T₁] [CommRing T₂]
    (h₁ : Subsingleton (Ht q (sp (LaurentPolynomial T₁)) n i))
    (h₂ : Subsingleton (Ht q (sp (LaurentPolynomial T₂)) n i)) :
    Subsingleton (Ht q (sp (LaurentPolynomial (T₁ × T₂))) n i) := by
  let e := RingEquiv.ofBijective (laurentProd T₁ T₂)
    ⟨laurentProd_injective T₁ T₂, laurentProd_surjective T₁ T₂⟩
  refine subsingleton_of_ringEquiv q n i e ⟨fun x y => ?_⟩
  exact (GlobalTheory.EtC.ProdCoh.ht_prod_bijective q _ _ n i).1 (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
end GlobalTheory.EtC.LaurentFinite
