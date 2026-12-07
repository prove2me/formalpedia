-- Prove2me | solution 1 for GlobalTheory.JSW.NzSph.act_fin_eq_of_outside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:39:29.680169+00:00
-- url     : https://prove2.me/submissions/2bc6557f-6426-4be2-aefd-d3d5d3de6ac3

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_97.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSphericalVectorOfSatakeFamilyStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishingStatement
import Definitions.hex_db.hex_c2.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Spherical
import Definitions.hex_18.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicGLMemIntegralCofinitePlacesStatement
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicGLAgreeOutsideTrivialOnFinsetStatement
import Definitions.hex_73.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdicCompletionGLDiagonalPoweStatement
import Definitions.hex_09.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAutomorphicFormFixedOfLocallyIntegralFixedStatement
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericalCuspFormWhittakerNeZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8b.hex_cd.Thm_GlobalTheory_T_smoothAutomorphicForm_fixed_of_locally_integral_fixed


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
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.NzSph
namespace GlobalTheory.JSW.NzSph
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a)
    (hφ : IsAutForm φ) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ w ∉ S, ∀ k ∈ KGL w a, act (.fin (locGL E a w k)) φ = φ) (k : GL (Fin a) (Af E))
    (hk : ∀ w ∉ S, GeneralLinearGroup.map (pLoc E w) k ∈ KGL w a)
    (hk1 : ∀ w ∈ S, GeneralLinearGroup.map (pLoc E w) k = 1) : act (.fin k) φ = φ :=
  GlobalTheory.T.smoothAutomorphicForm_fixed_of_locally_integral_fixed E a φ hφ S hS k hk hk1
end GlobalTheory.JSW.NzSph
