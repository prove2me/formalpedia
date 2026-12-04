-- Prove2me | solution 1 for P2M_GlobalTheory_OntoChain_mem_eigenspace_iff__74408e313520
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:31.805049+00:00
-- url     : https://prove2.me/submissions/cf910adb-c291-49e9-9251-9fcd966d0f17

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_9f.hex_0d.Thm_GlobalTheory_OntoChain_twRep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL] {n : ℕ}
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G] (A : Arith.FormsL LL Ks (Fin n → LL) W G)
omit [Fintype G]
namespace GlobalTheory.OntoChain
theorem _root_.solution (J : Subgroup G) (lam : J →* LLˣ) (x : Fin n → LL) :
    x ∈ A.typeP J lam ↔ ∀ p : J, twRep A p x = ((lam p : LLˣ) : LL) • x := by
  show (∀ p : J, A.ρ p x = ((A.chi p * lam p : LLˣ) : LL) • x) ↔ _
  refine forall_congr' fun p => ?_
  rw [twRep_apply, Units.val_mul, mul_smul]
  constructor
  · intro h
    rw [h, smul_smul, Units.inv_mul, one_smul]
  · intro h
    rw [← h, smul_smul, Units.mul_inv, one_smul]
end GlobalTheory.OntoChain
