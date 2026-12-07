-- Prove2me | solution 1 for UpperTheory.One.M.Sph.satAgree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:24.361431+00:00
-- url     : https://prove2.me/submissions/38f9b3f9-7b28-4269-8722-8e80b1b5918c

import Definitions.hex_9d.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_GoodAUIso
import Definitions.hex_df.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterSphericalInertPlaceStatement
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSatakeParameterAtInertPlaceOfSphericalStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterInertDatumOfDictionarySpherStatement
import Definitions.hex_14.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionaryStatement
import Definitions.hex_45.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertSatakeParametersAgreeUnderDictionaryStatement
import Definitions.hex_a9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalReciprocityUnramifiedSpherical
import Definitions.hex_52.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SphRead
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_af.hex_bb.Thm_GlobalTheory_T_inert_satake_parameters_agree_under_dictionary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.One UpperTheory.One.M UpperTheory.One.M.Sph
namespace UpperTheory.One.M.Sph
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (F : FinIso L n) (π : NG.AutRep L n) (U : Submodule ℂ (UA L n → ℂ)), Dict F π U → ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)), NG.OverPl w v → (SphAtG π v → IsUnramU U w) ∧ ∀ (s : w.adicCompletion L →+* w.adicCompletion L) (ϖ : w.adicCompletion L) (q : ℕ), (∀ x : L, s (algebraMap L _ x) = algebraMap L _ (IsCMField.complexConj L x)) → Formalism.UG.IsUnramInv ϖ s q → (∃ Dv : InertDatum L n v w, Dv.σw = s ∧ Dv.ϖ = ϖ) ∧ ∀ (Dv : InertDatum L n v w) (α : Fin (n / 2) → ℂ), Dv.σw = s → Dv.ϖ = ϖ → NG.SatAt π Dv α → ∃ α' : Fin (n / 2) → ℂˣ, (∀ i, (α' i : ℂ) = α i) ∧ HasSatAt U w s ϖ q α' :=
  fun L _ _ _ n F π U hD v w h => ⟨fun hs => (GlobalTheory.T.inert_satake_parameters_agree_under_dictionary L n F π U hD v w h).1 hs.1, (GlobalTheory.T.inert_satake_parameters_agree_under_dictionary L n F π U hD v w h).2⟩
end UpperTheory.One.M.Sph
