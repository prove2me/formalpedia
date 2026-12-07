-- Prove2me | solution 2 for GlobalTheory.LocalNormProd.natCast_eq_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:25.658553+00:00
-- url     : https://prove2.me/submissions/b6f0dc5b-55be-449a-9727-886a825a5566

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
theorem solution (n : ℕ) :
    (n : Fv F v) = NumberField.FinitePlace.embedding v (algebraMap (𝓞 F) F (n : 𝓞 F)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
