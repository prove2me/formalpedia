-- Prove2me | solution 1 for GlobalTheory.TamOne.tmul_algebraMap_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:01:29.156164+00:00
-- url     : https://prove2.me/submissions/ab9a7ea0-cb1b-48cf-b896-b234428f978b

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open scoped WithZero
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TamOne
theorem _root_.solution {F E' A : Type} [Field F] [Field E'] [Algebra F E'] [CommRing A] [Algebra F A]
    (c : F) (a : A) (y : E') : a ⊗ₜ[F] (algebraMap F E' c * y) = (algebraMap F A c * a) ⊗ₜ[F] y := by
  rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def]
end GlobalTheory.TamOne
