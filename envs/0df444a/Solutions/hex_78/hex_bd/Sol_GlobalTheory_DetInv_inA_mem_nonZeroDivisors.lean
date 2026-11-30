-- Prove2me | solution 1 for GlobalTheory.DetInv.inA_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:09:23.451057+00:00
-- url     : https://prove2.me/submissions/b1f9dd18-8807-4000-aa51-f251d655ab29

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatible
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_fontaineAinf_localDomain_xiAdic_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ a : Ainf p O, a ≠ 0 → (inA a : RL p O Λ) ∈ nonZeroDivisors (RL p O Λ) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ a ha
  haveI : IsDomain (Ainf p O) := (GlobalTheory.T.fontaineAinf_localDomain_xiAdic_order p C v O hv ε hε).1
  haveI : Module.IsTorsionFree ℤ_[p] Λ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective ℤ_[p] Λ)
  haveI : Module.Free ℤ_[p] Λ := Module.free_of_finite_type_torsion_free'
  haveI : Module.Free (Ainf p O) (RL p O Λ) := inferInstance
  haveI : Module.IsTorsionFree (Ainf p O) (RL p O Λ) := inferInstance
  have key : ∀ r : RL p O Λ, inA a * r = 0 → r = 0 := by
    intro r hr
    rw [← Algebra.smul_def] at hr
    exact (smul_eq_zero.mp hr).resolve_left ha
  refine mem_nonZeroDivisors_iff_right.mpr fun r hr => key r ?_
  rwa [mul_comm]
end GlobalTheory.DetInv
