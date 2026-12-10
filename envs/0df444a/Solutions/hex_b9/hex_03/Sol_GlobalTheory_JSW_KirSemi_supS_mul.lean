-- Prove2me | solution 1 for GlobalTheory.JSW.KirSemi.supS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:51.482415+00:00
-- url     : https://prove2.me/submissions/42a86823-3e82-4d7b-b882-0ce3023efd13

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_98.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalMirabolicWhittakerStatement
import Definitions.hex_f9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMirabolicScalarUnitaryDecompositionArchimeStatement
import Definitions.hex_d2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlobalWhittakerCoefficientArchimedeanStatement
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnitMemOpenArchimedeanUnitsStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirSemi
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.KirSemi
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 E))) {x y : GA E a} (hx : x ∈ supS E a S)
    (hy : y ∈ supS E a S) : x * y ∈ supS E a S := by
  intro w hw
  rw [map_mul, hx w hw, hy w hw, one_mul]
end GlobalTheory.JSW.KirSemi
