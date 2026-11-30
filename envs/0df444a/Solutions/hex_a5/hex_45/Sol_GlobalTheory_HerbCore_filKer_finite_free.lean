-- Prove2me | solution 1 for GlobalTheory.HerbCore.filKer_finite_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:26.709543+00:00
-- url     : https://prove2.me/submissions/8ea3562c-5571-4d5c-bc1f-1e8968db30b9

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_fa.hex_b8.Thm_GlobalTheory_HerbCore_mem_filKer_iff
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_IsSaturatedIn_finite_of_valuationRing
import Theorems.hex_cf.hex_cd.Thm_GlobalTheory_IsSaturatedSubmodule_finite_of_valuationRing
import Theorems.hex_cb.hex_67.Thm_GlobalTheory_IsSaturatedSubmodule_free_of_valuationRing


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
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution (hsat : ∀ (c : Int0 v) (x : Fin N → RS a), c ≠ 0 → c • x ∈ Fil → x ∈ Fil)
    (τ : S) : Module.Finite (Int0 v) (filKer a Fil τ) ∧ Module.Free (Int0 v) (filKer a Fil τ) := by
  have hmon : (∏ s, (X - Polynomial.C (a s)) : (Int0 v)[X]).Monic :=
    monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  haveI : Module.Finite (Int0 v) (RS a) := hmon.finite_adjoinRoot
  haveI : Module.Free (Int0 v) (RS a) := hmon.free_adjoinRoot
  haveI : Module.Free (Int0 v) (Fin N → RS a) := inferInstance
  haveI : Module.IsTorsionFree (Int0 v) (Fin N → RS a) := Module.Free.instIsTorsionFree _ _
  have hsat' : GlobalTheory.IsSaturatedSubmodule (filKer a Fil τ) := by
    rw [GlobalTheory.isSaturatedSubmodule_iff]
    intro c hc x hx
    rw [mem_filKer_iff] at hx ⊢
    refine ⟨hsat c x hc hx.1, ?_⟩
    have h2 : c • (cofac a τ • x) = 0 := by rw [smul_comm]; exact hx.2
    exact (smul_eq_zero.mp h2).resolve_left hc
  exact ⟨hsat'.finite_of_valuationRing, hsat'.free_of_valuationRing⟩
end GlobalTheory.HerbCore
