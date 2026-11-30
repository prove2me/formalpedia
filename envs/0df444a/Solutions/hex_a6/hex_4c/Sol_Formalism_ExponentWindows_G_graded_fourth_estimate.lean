-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_fourth_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:09:40.865394+00:00
-- url     : https://prove2.me/submissions/d883b92e-747c-4724-b3d6-094ce37aee4f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_c7.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sub
import Theorems.hex_d4.hex_1b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_zero
import Theorems.hex_5c.hex_a2.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_ne
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_88.hex_7c.Thm_Formalism_ExponentWindows_G_xi_shift_holds
import Theorems.hex_c0.hex_12.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_grd_cst
import Theorems.hex_43.hex_ec.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cst_add
import Theorems.hex_ce.hex_1c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_sub
import Theorems.hex_7f.hex_2b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_cst
import Theorems.hex_72.hex_90.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_inv_zero
import Theorems.hex_f1.hex_70.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_coeff_mem
import Theorems.hex_4c.hex_ee.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_constant_coeff
import Theorems.hex_f8.hex_af.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_trace_sum_descends_to_base
import Theorems.hex_16.hex_eb.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fil_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolyFiltration := by
  intro LL Ks Δ D _ _ _ _ _ Lev ℓ s E h1 hd hE g Fil JS hg hJ f d hinv hf
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  set F := f - cstD Ks d with hFdef
  have hFX : F ∈ Xi Ks (fun i => Fil (-(i + (n : ℤ)))) :=
    (xi_shift_holds LL Ks D (fun i => Fil (-i)) (n : ℤ) F).mp hf
  have hinvF : Lev.Inv F := by
    intro j
    rw [hFdef, map_sub, hinv j,
      show Lev.δ j (cstD Ks d) = grd (Lev.τ j) (Lev.a j) (cstD Ks d) from rfl, grd_cst]
  have hI : ∀ i, Fil (-(i + (n : ℤ))) ≠ Fil (-i) → i ∈ JS := by
    intro i hne
    by_contra hJS
    have hc := fil_const Fil n (-(i + (n : ℤ))) (fun u hu1 hu2 => by
      by_contra hu
      apply hJS
      have := hJ u (-i - u) hu (by omega) (by omega)
      rwa [show -u - (-i - u) = i by ring] at this)
    apply hne
    rw [hc]
    congr 1
    omega
  obtain ⟨d0, hd0, hsum⟩ := trace_sum_descends_to_base Lev ℓ s E h1 hd hE (Fil (-(0 + (n : ℤ)))) (cf F 0)
    ((mem_Xi.mp hFX) 0) (fun j => inv_zero Lev F hinvF j)
  refine ⟨(PPoly Lev.u ℓ E JS).eval 1 • d +
    (∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) • d0, ?_⟩
  have key : Lev.pAct (PPoly Lev.u ℓ E JS) f - cstD Ks ((PPoly Lev.u ℓ E JS).eval 1 • d +
      (∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) • d0) =
      Lev.pAct (PPoly Lev.u ℓ E JS) F - cstD Ks
        ((∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) • d0) := by
    rw [hFdef, pAct_sub, pAct_cst, cst_add]
    abel
  rw [key, mem_Xi]
  intro i
  rw [cf_sub]
  by_cases hi : i = 0
  · subst hi
    rw [polynomial_action_constant_coeff Lev ℓ s E h1 hE JS F, hsum, cf_cst_zero, TensorProduct.tmul_smul, sub_self]
    exact Submodule.zero_mem _
  · rw [cf_cst_ne _ hi, sub_zero]
    exact polynomial_action_coeff_mem Lev ℓ s E h1 hE JS (fun i => Fil (-(i + (n : ℤ)))) (fun i => Fil (-i)) hI F hFX i
      (Or.inl hi)
end Formalism.ExponentWindows.G
