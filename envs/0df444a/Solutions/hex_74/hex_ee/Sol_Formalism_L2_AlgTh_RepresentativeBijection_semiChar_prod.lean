-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.semiChar_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:48:50.565682+00:00
-- url     : https://prove2.me/submissions/7c40ab5f-9e6a-4397-ae3e-2ed5a533a88b

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_ea.hex_1b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_mem_prodSub
import Theorems.hex_b0.hex_ba.Thm_Formalism_L2_AlgTh_RepresentativeBijection_altE_prod
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
variable (H : Sesq (M → ℂ)) (H' : Sesq (M' → ℂ)) (hHd : ∀ x y, H' x y = ∑ i, H (sl e i x) (sl e i y))
include hHd
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution {B : AddSubgroup (M → ℂ)} {α : (M → ℂ) → ℂ} (hα : IsSemiChar H B α) :
    IsSemiChar H' (prodSub e B) (fun x => ∏ i, α (sl e i x)) := by
  obtain ⟨h1, h2⟩ := hα
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [mem_prodSub] at hx
    refine Finset.prod_induction _ (fun z => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun i _ => h1 _ (hx i)
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · rw [mem_prodSub] at hx hy
    simp only [sl_add]
    rw [Finset.prod_congr rfl fun i _ => h2 _ (hx i) _ (hy i), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, altE_prod (hHd := hHd), Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
end Formalism.L2.AlgTh.RepresentativeBijection
