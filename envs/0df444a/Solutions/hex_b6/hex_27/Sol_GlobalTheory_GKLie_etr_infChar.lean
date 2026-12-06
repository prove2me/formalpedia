-- Prove2me | solution 1 for GlobalTheory.GKLie.etr_infChar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:33.376192+00:00
-- url     : https://prove2.me/submissions/b60d2b54-2c8a-41dd-8485-144c5b52678b

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_de.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandTraceConjInvertibleScalarMatrixStatement
import Definitions.hex_03.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ElementaryTracePowerCyclicWordsStatement
import Definitions.hex_a6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeAlgebraLiftMonoidSumStatement
import Definitions.hex_e3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormulaStatement
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Theorems.hex_ca.hex_8b.Thm_GlobalTheory_GKLie_gelf_coef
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
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) (χ : Fin n → ℂ)
    (hχ : HasInfChar ε χ ρ) (k : ℕ) (v : kFinVec ε ρ) :
    etr (fun a b => gAct hρ hV (single a b 1)) (k + 1) v = gelfVal χ (k + 1) • v := by
  set T := etr (fun a b => gAct hρ hV (single a b 1)) (k + 1) with hT
  have h1 : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [Formalism.REAL.inUJ]
  have key : ∀ w' : kFinVec ε ρ, ⟪(w' : H), (T v : H)⟫_ℂ = gelfVal χ (k + 1) * ⟪(w' : H), (v : H)⟫_ℂ := by
    intro w'
    have := (hχ v w' v.2 w'.2).2 k 1 h1
    rw [gelf_coef hρ hV] at this
    simpa [hρ.1] using this
  set z : kFinVec ε ρ := T v - gelfVal χ (k + 1) • v with hz
  have hzH : (z : H) = (T v : H) - gelfVal χ (k + 1) • (v : H) := by
    rw [hz, Submodule.coe_sub, Submodule.coe_smul]
  have hzz : ⟪(z : H), (z : H)⟫_ℂ = 0 := by
    conv_lhs => arg 3; rw [hzH]
    rw [inner_sub_right, inner_smul_right, key z, sub_self]
  have h0 : (z : H) = 0 := inner_self_eq_zero.1 hzz
  exact sub_eq_zero.1 (Subtype.ext h0)
