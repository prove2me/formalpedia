-- Prove2me | solution 1 for GlobalTheory.DblTr.conjLin_eq_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:42.986266+00:00
-- url     : https://prove2.me/submissions/34ad6f03-f15d-4101-9fd5-4a4ec4b5e098

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperator
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_35.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2Statement
import Definitions.hex_66.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialRightPreservesL2NormStatement
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinEqOfEqOn
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_ConjSch_conj_mem_schA
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval GlobalTheory.WeilTr
noncomputable section
open GlobalTheory GlobalTheory.DblTr
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.DblTr
theorem _root_.solution {κ κ₁ : Type} [Fintype κ] {T e : ((κ → AF F) → ℂ) →ₗ[ℂ] (κ₁ → AF F) → ℂ}
    (h : ∀ Φ ∈ schA F κ, T Φ = e Φ) : ∀ Φ ∈ schA F κ, conjLin T Φ = conjLin e Φ := fun Φ hΦ => by
  funext y
  rw [conjLin_apply, conjLin_apply, h _ (GlobalTheory.ConjSch.conj_mem_schA Φ hΦ)]
end GlobalTheory.DblTr
