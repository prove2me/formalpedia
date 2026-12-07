-- Prove2me | solution 1 for GlobalTheory.T.schrodinger_functional_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:37.500148+00:00
-- url     : https://prove2.me/submissions/7aecdb9d-32f1-45d9-8c22-ac573f928280

import Mathlib
import Definitions.hex_22.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFunctionalContinuous
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_e3.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFunctionalContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a7.hex_07.Thm_GlobalTheory_DblSiegelX_continuous_admitted_schr_linear
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ψ : AddChar (AF F) ℂ),
    IsStd ψ → ∀ (κ : Type) [Fintype κ], ∀ Λ ∈ (adeleClass F).adm κ, ∀ Φ ∈ schA F κ, ∀ (d : ℕ)
    (L : (Fin d → AE F E) →ₗ[AF F] (κ → AF F) × (κ → AF F)), Continuous fun u => Λ (schr ψ (L u) Φ) := by
  first | exact @GlobalTheory.DblSiegelX.continuous_admitted_schr_linear | exact GlobalTheory.DblSiegelX.continuous_admitted_schr_linear | (intros; apply GlobalTheory.DblSiegelX.continuous_admitted_schr_linear <;> assumption)
end _root_.GlobalTheory.T
