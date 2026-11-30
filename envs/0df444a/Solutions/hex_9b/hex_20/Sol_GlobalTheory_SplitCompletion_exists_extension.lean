-- Prove2me | solution 1 for GlobalTheory.SplitCompletion.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:16.222232+00:00
-- url     : https://prove2.me/submissions/d91bd121-f9e3-45c0-8f01-3a3d42a77417

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_08.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousExtension
import Definitions.hex_aa.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRingEquivSplitPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_17.Thm_GlobalTheory_ContinuousValuationExtension_exists_continuous_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.SplitCompletion
open scoped WithZeroTopology
namespace GlobalTheory.SplitCompletion
theorem _root_.solution {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 L)) (f : K →+* u.adicCompletion L)
    (hf : ∀ x, Valued.v (f x) = w.valuation K x) :
    ∃ φ : w.adicCompletion K →+* u.adicCompletion L, Continuous φ ∧
      (∀ x : K, φ (algebraMap K _ x) = f x) ∧ ∀ y, Valued.v (φ y) = Valued.v y := by
  first
  | exact @_root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension
  | exact _root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension
  | (apply _root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension <;> assumption)
  | (intros; apply _root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension <;> assumption)
  | (intros; apply @_root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.ContinuousValuationExtension.exists_continuous_extension ..)
end GlobalTheory.SplitCompletion
