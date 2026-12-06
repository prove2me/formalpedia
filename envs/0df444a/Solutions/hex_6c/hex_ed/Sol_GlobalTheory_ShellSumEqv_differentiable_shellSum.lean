-- Prove2me | solution 1 for GlobalTheory.ShellSumEqv.differentiable_shellSum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:08.684758+00:00
-- url     : https://prove2.me/submissions/8a7ca349-da81-4537-841d-30d77935a64f

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralShellsVanishBeyondPeriodRamifiedStatement
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_e7.hex_ea.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Cartan
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzero
import Theorems.hex_1f.hex_d6.Thm_GlobalTheory_ShellSumEqv_finite_shells
import Theorems.hex_51.hex_03.Thm_GlobalTheory_ShellSumEqv_shell_eq_mul
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.ShellSumEqv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
variable {ϖ : kˣ} {ν : kˣ →* ℂˣ} {e : ℕ}
theorem solution (hϖ : IsUnif ϖ) (hram : ¬ IsUnram ν) (hcond : CondLE ϖ e ν) {a : ℕ}
    {φ : Matrix (Fin a) (Fin a) k → ℂ} (hφ : φ ∈ SB (Matrix (Fin a) (Fin a) k)) :
    Differentiable ℂ fun w => shellSum (haarVol (KO k (Fin a))) ϖ ν w φ := by
  set F := (finite_shells hϖ hram hcond hφ).toFinset
  have h : (fun w => shellSum (haarVol (KO k (Fin a))) ϖ ν w φ) =
      fun w => ∑ m ∈ F, shell (haarVol (KO k (Fin a))) ϖ ν w φ m.1 := by
    funext w
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    simpa [F] using (⟨w, hm⟩ : ∃ z : ℂ, shell (haarVol (KO k (Fin a))) ϖ ν z φ m.1 ≠ 0)
  rw [h]
  refine Differentiable.fun_sum fun m _ => ?_
  show Differentiable ℂ fun w => shell (haarVol (KO k (Fin a))) ϖ ν w φ m.1
  rw [funext fun w => shell_eq_mul (ϖ := ϖ) (ν := ν) (haarVol (KO k (Fin a))) φ m.1 w]
  refine Differentiable.const_mul ?_ _
  have hp := nabs_pos' (gdet (diagGL fun i => ϖ ^ m.1 i))
  exact differentiable_id.const_cpow (Or.inl (by exact_mod_cast hp.ne'))
