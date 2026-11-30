-- Prove2me | solution 1 for GlobalTheory.HerbFin.finite_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:44.859952+00:00
-- url     : https://prove2.me/submissions/30f78d2a-6f34-4322-8209-73bd619da597

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_8e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValInt
import Theorems.hex_0b.hex_79.Thm_GlobalTheory_HerbFin_eq_zero_of_smul_pi
import Theorems.hex_a2.hex_f8.Thm_GlobalTheory_HerbFin_sat_kerMul
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_IsSaturatedIn_finite_of_valuationRing
import Theorems.hex_cf.hex_cd.Thm_GlobalTheory_IsSaturatedSubmodule_finite_of_valuationRing
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbFin
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S]
  [DecidableEq S]
namespace GlobalTheory.HerbFin
theorem _root_.solution : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (S : Type) [Fintype S] [DecidableEq S] (a : S → Int0 v), Function.Injective a → ∀ (N : ℕ) (Fil : Submodule (RS a) (Fin N → RS a)), (∀ (c : Int0 v) (x : Fin N → RS a), c ≠ 0 → c • x ∈ Fil → x ∈ Fil) → ∀ τ : S, Module.Finite (Int0 v) (Fil.restrictScalars (Int0 v)) ∧ Module.Finite (Int0 v) (preEig a Fil τ) ∧ Module.Finite (Int0 v) (filKer a Fil τ) ∧ Module.Finite (Int0 v) (eigSub a τ (Fin N → RS a)) ∧ Module.Finite (Int0 v) (eigSub a τ ((Fin N → RS a) ⧸ Fil)) ∧ Module.Finite (Int0 v) (eigSub a τ Fil) ∧ Module.Finite (Int0 v) (kerMul a (cofac a τ) Fil) := by
  intro C _ v S _ _ a _ N Fil hFil τ
  have hsatF : GlobalTheory.IsSaturatedSubmodule (Fil.restrictScalars (Int0 v)) :=
    GlobalTheory.isSaturatedSubmodule_iff.2 fun c hc x hx => hFil c x hc hx
  have hT1 : ∀ (c : Int0 v) (y : Fin N → RS a), c ≠ 0 → c • y = 0 → y = 0 :=
    fun c y hc h => eq_zero_of_smul_pi a hc h
  have hT2 : ∀ (c : Int0 v) (y : Fil), c ≠ 0 → c • y = 0 → y = 0 := fun c y hc h =>
    Subtype.ext (hT1 c y hc (congrArg Subtype.val h))
  have hT3 : ∀ (c : Int0 v) (y : (Fin N → RS a) ⧸ Fil), c ≠ 0 → c • y = 0 → y = 0 := by
    intro c y hc h
    induction y using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      rw [Submodule.Quotient.mk_eq_zero]
      exact hFil c x hc h
  have hF : Module.Finite (Int0 v) (Fil.restrictScalars (Int0 v)) := hsatF.finite_of_valuationRing
  have hFil' : Module.Finite (Int0 v) Fil := hF
  have hQ : Module.Finite (Int0 v) ((Fin N → RS a) ⧸ Fil) :=
    Module.Finite.of_surjective (proj a Fil) (Submodule.mkQ_surjective Fil)
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsatF.comap (mulR a N (lin a τ))).finite_of_valuationRing
  · refine (hsatF.inf ?_).finite_of_valuationRing
    exact sat_kerMul a (cofac a τ) (Fin N → RS a) hT1
  · exact (sat_kerMul a (lin a τ) (Fin N → RS a) hT1).finite_of_valuationRing
  · exact (sat_kerMul a (lin a τ) _ hT3).finite_of_valuationRing
  · exact (sat_kerMul a (lin a τ) Fil hT2).finite_of_valuationRing
  · exact (sat_kerMul a (cofac a τ) Fil hT2).finite_of_valuationRing
end GlobalTheory.HerbFin
