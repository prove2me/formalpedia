-- Prove2me | solution 1 for GlobalTheory.OriginResidue.algebraMap_eq_constToResidue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:50.177655+00:00
-- url     : https://prove2.me/submissions/0ae1fbe9-d9cb-452f-8cff-1610640e65d2

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalStageTensorPolynomialOrigin
import Definitions.hex_5c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealEtaleOverOrigin
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_LocalStage_mem_originIdeal_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OriginResidue
variable {A : Type} [CommRing A] [IsLocalRing A]
namespace GlobalTheory.OriginResidue
theorem _root_.solution [(GlobalTheory.KeyOriginCut.originIdeal A).IsPrime] (f : Polynomial A) :
    algebraMap (Polynomial A) (GlobalTheory.KeyOriginCut.originIdeal A).ResidueField f =
      constToResidue (f.coeff 0) := by
  simp only [constToResidue, RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero,
    GlobalTheory.LocalStage.mem_originIdeal_iff]
  simp
end GlobalTheory.OriginResidue
