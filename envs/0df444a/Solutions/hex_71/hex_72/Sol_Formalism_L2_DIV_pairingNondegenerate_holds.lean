-- Prove2me | solution 1 for Formalism.L2.DIV.pairingNondegenerate_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:22:24.165682+00:00
-- url     : https://prove2.me/submissions/d457b512-0030-4634-bbeb-953f6e7e9beb

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Theorems.hex_54.hex_43.Thm_Formalism_L2_DIV_ps_blockAct_injective
import Theorems.hex_41.hex_09.Thm_Formalism_L2_DIV_ps_fock_sep
import Theorems.hex_dd.hex_12.Thm_Formalism_L2_DIV_ps_blockAct_mem_VV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_0d.Thm_Formalism_L2_DIV_extNormPos
import Theorems.hex_f8.hex_82.Thm_Formalism_L2_DIV_fockL_symm
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
import Theorems.hex_e4.hex_a7.Thm_Formalism_L2_DIV_pairP_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : PairNondeg := by
  intro K _ _ _ ι _ n lam G hG
  have hGt : ∀ τ, IsUnit ((G τ)ᵀ).det := fun τ => by rw [Matrix.det_transpose]; exact hG τ
  have hc : gramTw lam G / extNorm K lam ≠ 0 := by
    obtain ⟨r, hr, he⟩ := extNormPos K ι n lam
    refine div_ne_zero ?_ ?_
    · unfold gramTw
      exact Finset.prod_ne_zero_iff.mpr fun τ _ => zpow_ne_zero _ (hG τ).ne_zero
    · rw [he]
      exact (map_ne_zero (algebraMap ℚ K)).mpr hr.ne'
  have e : (Formalism.GradedWeylDivisibility.blockAct K (n := n) fun τ => (G τ)ᵀ).comp (Formalism.GradedWeylDivisibility.blockAct K fun τ => ((G τ)ᵀ)⁻¹) =
      AlgHom.id K _ := by
    rw [blockAct_comp, ← blockAct_one]
    congr 1
    funext τ
    exact Matrix.nonsing_inv_mul _ (hGt τ)
  constructor
  · intro x hx
    apply Subtype.ext
    refine ps_fock_sep lam x.1 x.2 fun y hy => ?_
    have h1 := hx ⟨Formalism.GradedWeylDivisibility.blockAct K (fun τ => ((G τ)ᵀ)⁻¹) y, ps_blockAct_mem_VV lam _ hy⟩
    rw [pairK_apply, pairP_apply, ← AlgHom.comp_apply, e] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  · intro y hy
    apply Subtype.ext
    have h0 : Formalism.GradedWeylDivisibility.blockAct K (fun τ => (G τ)ᵀ) y.1 = 0 := by
      refine ps_fock_sep lam _ (ps_blockAct_mem_VV lam _ y.2) fun x hx => ?_
      have h1 := hy ⟨x, hx⟩
      rw [pairK_apply, pairP_apply] at h1
      rw [fockL_symm, (mul_eq_zero.mp h1).resolve_left hc, star_zero]
    exact ps_blockAct_injective _ hGt (by rw [h0, Submodule.coe_zero, map_zero])
end Formalism.L2.DIV
