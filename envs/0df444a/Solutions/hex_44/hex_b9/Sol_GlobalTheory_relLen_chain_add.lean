-- Prove2me | solution 1 for GlobalTheory.relLen_chain_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:09.013201+00:00
-- url     : https://prove2.me/submissions/84d51965-4d3e-47e9-9fbf-b49dd82343da

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_ec.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLenChainAdd
import Theorems.hex_e3.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_v_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (M : Type)
    [AddCommGroup M] [Module (Int0 v) M] (X'' X' X : Submodule (Int0 v) M) (r₁ r₂ : ℝ),
    RelLen v X'' X' r₂ → RelLen v X' X r₁ → RelLen v X'' X (r₁ + r₂) := by
  intro C _ v M _ _ X'' X' X r₁ r₂ h₂ h₁
  obtain ⟨n, b, b', A, hA, hr₂⟩ := h₂
  obtain ⟨m, c, c', B, hB, hr₁⟩ := h₁
  have hnm : n = m := by simpa using Fintype.card_congr (b.indexEquiv c')
  subst hnm
  have hU : ∀ i, (b i : M) = ∑ j, c'.toMatrix b j i • (c' j : M) := by
    intro i
    have := congrArg X'.subtype (c'.sum_repr (b i))
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    simp only [Basis.toMatrix_apply]
    exact this.symm
  have u : IsUnit (c'.toMatrix b).det := by
    let _ := c'.invertibleToMatrix b
    exact Matrix.isUnit_det_of_invertible _
  refine ⟨n, c, b', B * c'.toMatrix b * A, fun k => ?_, ?_⟩
  · rw [hA k]
    simp_rw [hU, hB, Finset.smul_sum, smul_smul]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ring
  · rw [Matrix.det_mul, Matrix.det_mul, Subring.coe_mul, Subring.coe_mul, v.map_mul, v.map_mul,
      v_unit v u, add_zero, hr₁, hr₂]
    rfl
end GlobalTheory
