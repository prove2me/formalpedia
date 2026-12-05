-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.JetAlgebraic.Root4.deriv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:41.686974+00:00
-- url     : https://prove2.me/submissions/8be0f7c0-2a84-4d80-b844-790e6b0ea2b0

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficient
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Theorems.hex_30.hex_51.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_step4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetAlgebraic
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThetaAlgebraic Formalism.L2.Th1.H
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type}
variable {S : Set (V → ℂ)} {v : ι → V}
variable {n : Type} [Fintype n]
theorem solution {f : (n → ℂ) → ℂ} (h : Root4 f) (u : AV n) : Root4 fun y => fderiv ℂ f y u.1 := by
  have h1 : ContDiff ℂ ⊤ fun y => fderiv ℂ f y u.1 := (h.1.fderiv_right le_top).clm_apply contDiff_const
  refine ⟨h1, ?_⟩
  set g := fun y => fderiv ℂ f y u.1 with hg
  have key : ∀ s : Finset (Fin 4), Gen (Subtype.val : AV (Fin 4 × n) → _) fun z => ∏ a, (if a ∈ s then g else f) (sl a z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.2
    | insert a s ha ih =>
      have := step4 (fun a => if a ∈ s then g else f) (fun b => by
        split_ifs
        exacts [h1.differentiable (by simp), h.1.differentiable (by simp)]) ih a u
      convert this using 4 with z b
      by_cases hb : b = a
      · subst hb; simp [ha, hg]
      · simp [hb]
  simpa using key Finset.univ
