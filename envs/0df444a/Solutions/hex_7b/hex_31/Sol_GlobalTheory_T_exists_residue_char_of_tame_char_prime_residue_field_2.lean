-- Prove2me | solution 2 for GlobalTheory.T.exists_residue_char_of_tame_char_prime_residue_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:15.928921+00:00
-- url     : https://prove2.me/submissions/43e75cf7-92dd-48fb-9a9d-99548b965085

import Mathlib
import Definitions.hex_1a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharOfTameCharPrimeResidueField
import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_36.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRootStatement
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTameQuotientJointPowersTameGeneratorStatement
import Definitions.hex_ff.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootOfUnityCongrUnitAtPlaceStatement
import Definitions.hex_91.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharEqOfApplyRootEqStatement
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharEqOfTameRepCongrStatement
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharOfTameCharPrimeResidueFieldStatement
import Theorems.hex_61.hex_df.Thm_GlobalTheory_TameTau_tameChar_of_prime_residue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (P : HeightOneSpectrum (𝓞 E)) (g : ℕ), g.Prime → normV P = g → ((g : ℕ) : 𝓞 E) ∈ P.asIdeal → ∀ {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (χ : G E Ω →* Oˣ), Continuous (fun g => ((χ g : Oˣ) : O)) → (∀ A : ValuationSubring Ω, IsPlaceOver A P → ∀ σ ∈ Ine (F := E) A, χ σ ^ (g - 1) = 1) → ∃ τ : (ZMod g)ˣ →* Oˣ, ∀ (x : (ZMod g)ˣ) (u : 𝓞 E), (((x : ZMod g).val : 𝓞 E) - u) ∈ P.asIdeal → τ x = NX.tameVal χ P 1 u := by
  first | exact @GlobalTheory.TameTau.tameChar_of_prime_residue | exact GlobalTheory.TameTau.tameChar_of_prime_residue | (intros; apply GlobalTheory.TameTau.tameChar_of_prime_residue <;> assumption)
end _root_.GlobalTheory.T
