-- Prove2me | solution 1 for GlobalTheory.T.exists_admissible_finiteFactor_archimedeanSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:31:18.090801+00:00
-- url     : https://prove2.me/submissions/dbdac525-282e-4106-8829-22e0a99ea2be

import Mathlib
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleFiniteFactorArchimedeanSchwartz
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleFiniteFactorArchimedeanSchwartzStatement
import Theorems.hex_1b.hex_e5.Thm_GlobalTheory_ArchUniq_exists_admissible_finite_factor
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (κ : Type) [Fintype κ], ∃ r₀ : (κ → AF F) → ℂ,
    (∀ f : SInf F κ, Rest (evI F) (⇑f) r₀) ∧
    ∀ f₁ f₂ : SInf F κ, tens (evI F) (⇑f₁) r₀ = tens (evI F) (⇑f₂) r₀ → f₁ = f₂ := by
  first | exact @GlobalTheory.ArchUniq.exists_admissible_finite_factor | exact GlobalTheory.ArchUniq.exists_admissible_finite_factor | (intros; apply GlobalTheory.ArchUniq.exists_admissible_finite_factor <;> assumption)
end _root_.GlobalTheory.T
