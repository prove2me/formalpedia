-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.measurable_Kr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:37.554153+00:00
-- url     : https://prove2.me/submissions/250ba8cf-051f-45a8-b469-3a07c2f30396

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_9b.hex_40.Thm_GlobalTheory_CompanionTheory_RankinKernel_measurable_chF
import Theorems.hex_7f.hex_1f.Thm_GlobalTheory_CompanionTheory_RankinKernel_isUnit1_mul
import Theorems.hex_ed.hex_43.Thm_GlobalTheory_CompanionTheory_RankinKernel_isUnit1_inv
import Theorems.hex_b7.hex_50.Thm_GlobalTheory_CompanionTheory_RankinKernel_measurable_dt
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution {ν c : Fˣ →* ℂˣ} (hν : IsUnit1 ν) (hc : IsUnit1 c) (s : ℂ) :
    Measurable (fun p : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F) => Kr ν c s p.2.1 p.1 p.2.2) := by
  have a1 : Measurable fun p : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F) => dt p.2.1 p.1 :=
    measurable_dt.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have a2 : Measurable fun p : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F) => dt p.2.2 p.1 :=
    measurable_dt.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  have a3 : Measurable fun p : (Fin 2 → F) × (Fin 2 → F) × (Fin 2 → F) => dt p.2.1 p.2.2 :=
    measurable_dt.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have f1 := (measurable_chF (isUnit1_mul hν hc).1 (s - 1)).comp a1
  have f2 := (measurable_chF (isUnit1_mul (isUnit1_inv hν) hc).1 (s - 1)).comp a2
  have f3 := (measurable_chF (isUnit1_inv hc).1 (-s)).comp a3
  exact (f1.mul f2).mul f3
end GlobalTheory.CompanionTheory.RankinKernel
