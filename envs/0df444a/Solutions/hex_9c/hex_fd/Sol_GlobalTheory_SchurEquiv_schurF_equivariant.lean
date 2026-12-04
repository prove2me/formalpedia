-- Prove2me | solution 1 for GlobalTheory.SchurEquiv.schurF_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:30:37.130263+00:00
-- url     : https://prove2.me/submissions/14a2a658-1435-44ca-b3eb-3b3a487b58f8

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
import Theorems.hex_c2.hex_6a.Thm_GlobalTheory_SchurEquiv_superDiag_eq_sd
import Theorems.hex_15.hex_99.Thm_GlobalTheory_SchurEquiv_Aof_isUT
import Theorems.hex_d6.hex_b7.Thm_GlobalTheory_SchurEquiv_Dof_isUT
import Theorems.hex_10.hex_72.Thm_GlobalTheory_SchurEquiv_Dof_mul
import Theorems.hex_5b.hex_15.Thm_GlobalTheory_SchurEquiv_isUnit_Dof_mul_iff
import Theorems.hex_a1.hex_c5.Thm_GlobalTheory_SchurEquiv_Yof_mul
import Theorems.hex_56.hex_23.Thm_GlobalTheory_SchurEquiv_Scof_mul
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_SchurEquiv_Xof_mul_entry
import Theorems.hex_50.hex_84.Thm_GlobalTheory_SchurEquiv_sd_blocks
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_SchurEquiv_mkGL_mem_NA
import Theorems.hex_15.hex_4f.Thm_GlobalTheory_SchurEquiv_mkGL_mul
import Theorems.hex_45.hex_07.Thm_GlobalTheory_SchurEquiv_psi_add
import Theorems.hex_64.hex_50.Thm_GlobalTheory_SchurEquiv_psiN_mkGL
import Theorems.hex_18.hex_0f.Thm_GlobalTheory_SchurEquiv_isUnit_Scof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurEquiv
open Matrix
namespace GlobalTheory.SchurEquiv
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ) (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ), (∀ u ∈ GlobalTheory.JSW.NA E (m + 1), ∀ g, β (u * g) = GlobalTheory.JSW.psiN u * β g) → (∀ u ∈ GlobalTheory.JSW.NA E (r + 1), ∀ g, b₁ (u * g) = GlobalTheory.JSW.psiN u * b₁ g) → ∀ u ∈ GlobalTheory.JSW.NA E (m + r + 1 + 1), ∀ g, schurF β b₁ χ (u * g) = GlobalTheory.JSW.psiN u * schurF β b₁ χ g := by
  intro E _ _ _ m r β b₁ χ hβ hb u hu g
  have hU : IsUT (u : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) := hu
  have hM : IsUnit (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  set M := (g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) with hMdef
  set U := (u : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)) with hUdef
  unfold schurF
  rw [Units.val_mul]
  by_cases hD : IsUnit (Dof M).det
  · rw [if_pos ((isUnit_Dof_mul_iff M hU).2 hD), if_pos hD, Xof_mul_entry M hU hD, Scof_mul M hU hD, Dof_mul M hU,
      Yof_mul M hU, mkGL_mul (Aof_isUT hU) (isUnit_Scof M hM hD), mkGL_mul (Dof_isUT hU) hD,
      hβ _ (mkGL_mem_NA (Aof_isUT hU)), hb _ (mkGL_mem_NA (Dof_isUT hU)), psiN_mkGL (Aof_isUT hU),
      psiN_mkGL (Dof_isUT hU)]
    have h : GlobalTheory.JSW.psiN u = psi (sd (Aof U)) * psi (Bof U (Fin.last m) 0) * psi (sd (Dof U)) := by
      rw [GlobalTheory.JSW.psiN, superDiag_eq_sd, sd_blocks, ← psi_add, ← psi_add]; rfl
    rw [h, psi_add]; ring
  · rw [if_neg (mt (isUnit_Dof_mul_iff M hU).1 hD), if_neg hD, mul_zero]
end GlobalTheory.SchurEquiv
